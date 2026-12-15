{-# OPTIONS --without-K #-}

open import Interval
module Cone (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Rows J

-- E labels an ordinary face; H labels its cone. The section s in the
-- argument of H carries the proper faces, with their dependencies.
record Data : Set₂ where
  constructor cone
  field
    B : I → Set₁
    good : Good B
    local : Local (B ₁)
    E : B ₁ → 𝒞
    H : (s : Γ B) → El (E (s ₁)) → 𝒞

module Build (d : Data) where
  open Data d
  open RowsOf B good local public

  Label : B ₁ → Set₁
  Label b = El (E b)

  -- Reading the zero row gives a section and an identification of its
  -- end. Move the ordinary label along that same identification.
  read : {b : B ₁} → View b → Label b → 𝒞
  read (s , p) y = H s (tr Label p y)

  end : (i : I) → B i → B ₁
  end i b = last i (fst (choose i b))

  extra : (i : I) (b : B i) → Label (end i b) → i ≡ ₀ → 𝒞
  extra i b y q = read (view (fst (choose i b)) q) y

  Guard : (i : I) (b : B i) → Label (end i b) → Set₁
  Guard i b y = (q : i ≡ ₀) → El (extra i b y q)

  -- This is the entire formula for the new line of labels.
  opaque
    A : (i : I) → B i → 𝒞
    A i b = Σ (Label (end i b)) (Guard i b) ,
      local-Σ (Guard i b) (snd (E (end i b))) (λ y →
        local-Π (λ q → El (extra i b y q)) (λ q → snd (extra i b y q)))

    -- At ₁ forget the empty field, then correct the argument of E.
    terminal : (b : B ₁) → El (A ₁ b) ≃ Label b
    terminal b = forget then move Label (finish (choose ₁ b))
      where
      forget : El (A ₁ b) ≃ Label (end ₁ b)
      forget = iso fst (λ y → y , (λ q → abort (apart q)))
        (λ { (y , z) → ap (λ t → y , t) (funext (λ q → abort (apart q))) })
        (λ _ → refl)

  opaque
    unfolding A
    endpoint : A ₁ ≡ E
    endpoint = funext (λ b → identify (ua (terminal b)))

    -- At ₀ only a single cone label remains. This proof never asks for
    -- smallness of the guard or of any interior value.
    initial : ((b : B ₁) → Small (Label b)) →
              ((s : Γ B) (y : Label (s ₁)) → Small (El (H s y))) →
              (b : B ₀) → Small (El (A ₀ b))
    initial e h b = small-Σ (Guard ₀ b) (e (end ₀ b)) small
      where
      small : (y : Label (end ₀ b)) → Small (Guard ₀ b y)
      small y =
        let u = view (fst (choose ₀ b)) refl
            c = h (fst u) (tr Label (snd u) y)
        in fst c , (snd c then reverse (at (λ q → El (extra ₀ b y q)) refl (refl , thin refl)))

    -- Vary i. The ends form a map into a fixed local type. The last
    -- product is supported at the origin even after a shift.
    vertical : Display B A
    vertical k b = eval-Σ (λ j → Label (base j)) guard
      (pull-local Label local (λ z → snd (E z)) base)
      (λ y → Support.supported (λ j → k ∨ j ≡ ₀) (bottom k)
        (λ j q → El (extra (k ∨ j) (b j) (y j) q)))
      where
      base : I → B ₁
      base j = end (k ∨ j) (b j)

      guard : (j : I) → Label (base j) → Set₁
      guard j = Guard (k ∨ j) (b j)

-- Now fix i and vary the data. The guard is a fixed index; each factor
-- is a test of H on an actual section of its argument line.
module Vary (d : I → Data) where
  open Data
  private module C (j : I) = Build (d j)

  Arguments : I → Set₁
  Arguments j = Σ (Γ (B (d j))) (λ s → C.Label j (s ₁))

  opaque
    unfolding Build.A
    horizontal : Display (λ j → B (d j) ₁) (λ j → E (d j)) →
                 Display Arguments (λ j a → H (d j) (fst a) (snd a)) →
                 (i : I) → Display (λ j → B (d j) i) (λ j → C.A j i)
    horizontal e h i k b = eval-Σ Y (λ j → C.Guard (k ∨ j) i (b j))
      (e k base) (λ y → eval-Π (λ j → Z j (y j)) (factor y))
      where
      base : (j : I) → B (d (k ∨ j)) ₁
      base j = C.end (k ∨ j) i (b j)

      Y : I → Set₁
      Y j = C.Label (k ∨ j) (base j)

      Z : (j : I) → Y j → i ≡ ₀ → Set₁
      Z j y q = El (C.extra (k ∨ j) i (b j) y q)

      factor : (y : Γ Y) (q : i ≡ ₀) → Eval (λ j → Z j (y j) q)
      factor y q = h k (λ j →
        let u = C.view (k ∨ j) (fst (C.choose (k ∨ j) i (b j))) q
        in fst u , tr (C.Label (k ∨ j)) (snd u) (y j))
