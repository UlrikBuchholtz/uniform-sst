{-# OPTIONS --without-K #-}

open import Interval
module Stage (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Cone J

-- P classifies the grades strictly below the one currently being
-- added. M is its matching type. All labels are local; K singles out
-- the inputs whose labels also have small presentations.
record Shape : Set₃ where
  no-eta-equality
  field
    P : Set₂
    M : P → Set₁
    Line : (I → P) → Set₁
    K : P → Set₁

    shifted : (p : I → P) → Line p → (k : I) → Line (λ j → p (k ∨ j))
    localM : (a : P) → Local (M a)
    goodM : (p : I → P) → Line p → Good (λ i → M (p i))
    smallM : (a : P) → K a → Small (M a)

  -- Add one family. An admissible line consists of a line of prefixes
  -- and a family passing the displayed evaluation test above it.
  Y : Set₂
  Y = Σ P (λ a → M a → 𝒞)

  Line⁺ : (I → Y) → Set₁
  Line⁺ w = Line (λ j → fst (w j)) × Display (λ j → M (fst (w j))) (λ j → snd (w j))

  K⁺ : Y → Set₁
  K⁺ w = K (fst w) × ((b : M (fst w)) → Small (El (snd w b)))

  shifted⁺ : (w : I → Y) → Line⁺ w → (k : I) → Line⁺ (λ j → w (k ∨ j))
  shifted⁺ w p k = shifted (λ j → fst (w j)) (fst p) k , shift (λ j → snd (w j)) (snd p) k

record Stage : Set₃ where
  no-eta-equality
  field shape : Shape
  open Shape shape public
  field
    X : Y → Set₁
    γ : (w : Y) → X w → I → P
    ε : (w : Y) (x : X w) → γ w x ₁ ≡ fst w

    localX : (w : Y) → Local (X w)
    goodX : (w : I → Y) → Line⁺ w → Good (λ i → X (w i))
    smallX : (w : Y) → K⁺ w → Small (X w)

    -- The two directions of the square γ (w j) (x j) i.
    vary-i : (w : Y) (x : X w) → Line (γ w x)
    vary-j : (w : I → Y) → Line⁺ w → (x : (j : I) → X (w j)) →
             (i : I) → Line (λ j → γ (w j) (x j) i)
    origin : (w : Y) → K⁺ w → (x : X w) → K (γ w x ₀)

  module Face (w : Y) (x : X w) where
    B : I → Set₁
    B i = M (γ w x i)

    good : Good B
    good = goodM (γ w x) (vary-i w x)

    E : B ₁ → 𝒞
    E b = snd w (tr M (ε w x) b)

    Tail : Set₁
    Tail = Σ (Γ B) (λ s → El (E (s ₁)))

  -- A first vertex, a section on the proper faces of the tail,
  -- and a label on the whole tail.
  N : Y → Set₁
  N w = Σ (X w) (Face.Tail w)

module Next (S : Stage) where
  open Stage S

  opaque
    localN : (w : Y) → Local (N w)
    localN w = local-Σ (Face.Tail w) (localX w) (λ x →
      local-Σ (λ s → El (Face.E w x (s ₁)))
        (local-Π (Face.B w x) (λ i → localM (γ w x i)))
        (λ s → snd (Face.E w x (s ₁))))

  -- First prove evaluation without a shift. For fixed i the sections
  -- in j are controlled by vary-j; exchange these two products.
  evalN : (w : I → Y) → Line⁺ w → Eval (λ j → N (w j))
  evalN w p = eval-Σ (λ j → X (w j)) (λ j → Face.Tail (w j)) (plain (goodX w p)) tails
    where
    tails : (x : (j : I) → X (w j)) → Eval (λ j → Face.Tail (w j) (x j))
    tails x = eval-Σ (λ j → Γ (F.B j)) (λ j s → El (F.E j (s ₁))) sections labels
      where
      module F (j : I) = Face (w j) (x j)

      sections : Eval (λ j → Γ (F.B j))
      sections = eval-Π F.B (λ i → plain (goodM (λ j → γ (w j) (x j) i) (vary-j w p x i)))

      labels : (s : (j : I) → Γ (F.B j)) → Eval (λ j → El (F.E j (s j ₁)))
      labels s = plain (along {D = λ j → snd (w j)} (snd p) (λ j → tr M (ε (w j) (x j)) (s j ₁)))

  opaque
    goodN : (w : I → Y) → Line⁺ w → Good (λ j → N (w j))
    goodN w p k = evalN (λ j → w (k ∨ j)) (shifted⁺ w p k)

  -- The only large product disappears by evaluation at the origin.
  smallN : (w : Y) → K⁺ w → Small (N w)
  smallN w k = small-Σ (Face.Tail w) (smallX w k) (λ x →
    small-Σ (λ s → El (Face.E w x (s ₁))) (sections x)
      (λ s → snd k (tr M (ε w x) (s ₁))))
    where
    sections : (x : X w) → Small (Γ (Face.B w x))
    sections x =
      let c = smallM (γ w x ₀) (origin w k x)
      in fst c , (snd c then reverse ((λ s → s ₀) , plain (Face.good w x)))

  nextShape : Shape
  nextShape = record
    { P = Y
    ; M = N
    ; Line = Line⁺
    ; K = K⁺
    ; shifted = shifted⁺
    ; localM = localN
    ; goodM = goodN
    ; smallM = smallN
    }

  open Shape nextShape using () renaming (Y to Z; Line⁺ to Line²; K⁺ to K²)

  -- The new family is precisely the one of Cone.Build, applied to
  -- the old boundary line, with the new filler G as cone label.
  input : (z : Z) → X (fst z) → Data
  input (w , G) x = cone (Face.B w x) (Face.good w x) (localM (γ w x ₁))
    (Face.E w x) (λ s y → G (x , s , y))

  module C (z : Z) (x : X (fst z)) = Build (input z x)

  γ⁺ : (z : Z) → X (fst z) → I → Y
  γ⁺ z x i = γ (fst z) x i , C.A z x i

  opaque
    assemble : {a b : P} {F : M a → 𝒞} {G : M b → 𝒞} (p : a ≡ b) →
               F ≡ (λ t → G (tr M p t)) → (a , F) ≡ (b , G)
    assemble refl refl = refl

  ε⁺ : (z : Z) (x : X (fst z)) → γ⁺ z x ₁ ≡ fst z
  ε⁺ z x = assemble {G = snd (fst z)} (ε (fst z) x) (C.endpoint z x)

  vertical : (z : Z) (x : X (fst z)) → Line⁺ (γ⁺ z x)
  vertical z x = vary-i (fst z) x , C.vertical z x

  horizontal : (z : I → Z) → Line² z → (x : (j : I) → X (fst (z j))) →
               (i : I) → Line⁺ (λ j → γ⁺ (z j) (x j) i)
  horizontal z p x i = vary-j w (fst p) x i , V.horizontal e h i
    where
    w : I → Y
    w j = fst (z j)

    module V = Vary (λ j → input (z j) (x j))

    e : Display (λ j → Face.B (w j) (x j) ₁) (λ j → Face.E (w j) (x j))
    e k b = snd (fst p) k (λ j → tr M (ε (w (k ∨ j)) (x (k ∨ j))) (b j))

    h : Display V.Arguments (λ j a → snd (z j) (x j , a))
    h k a = snd p k (λ j → x (k ∨ j) , a j)

  zero-end : (z : Z) → K² z → (x : X (fst z)) → K⁺ (γ⁺ z x ₀)
  zero-end (w , G) (k , g) x = origin w k x ,
    C.initial (w , G) x (λ b → snd k (tr M (ε w x) b)) (λ s y → g (x , s , y))

  step : Stage
  step = record
    { shape = nextShape
    ; X = λ z → X (fst z)
    ; γ = γ⁺
    ; ε = ε⁺
    ; localX = λ z → localX (fst z)
    ; goodX = λ z p → goodX (λ j → fst (z j)) (fst p)
    ; smallX = λ z k → smallX (fst z) (fst k)
    ; vary-i = vertical
    ; vary-j = horizontal
    ; origin = zero-end
    }

-- Empty prefix: a label on its unique boundary is a vertex.
empty : Shape
empty = record
  { P = 𝟙
  ; M = const 𝟙
  ; Line = const 𝟙
  ; K = const 𝟙
  ; shifted = λ _ _ _ → ⋆
  ; localM = λ _ → local-unit
  ; goodM = λ _ _ _ → local-unit
  ; smallM = λ _ _ → 𝟙 , iso (λ _ → ⋆) (λ _ → ⋆) (λ _ → refl) (λ _ → refl)
  }

start : Stage
start = record
  { shape = empty
  ; X = λ w → El (snd w ⋆)
  ; γ = λ _ _ _ → ⋆
  ; ε = λ _ _ → refl
  ; localX = λ w → snd (snd w ⋆)
  ; goodX = λ w p k → snd p k (λ _ → ⋆)
  ; smallX = λ w k → snd k ⋆
  ; vary-i = λ _ _ → ⋆
  ; vary-j = λ _ _ _ _ → ⋆
  ; origin = λ _ _ _ → ⋆
  }

stage : ℕ → Stage
stage zero = start
stage (suc n) = Next.step (stage n)
