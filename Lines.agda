{-# OPTIONS --without-K #-}

open import Interval
module Lines (J : Interval) where

open import HoTT
open Interval.Interval J

private variable
  X : Set₁
  B : I → Set₁

Γ : (I → Set₁) → Set₁
Γ B = (i : I) → B i

-- Evaluation is a left inverse of constants. We use the evaluation
-- presentation of locality for both constant and varying families.
Eval : (I → Set₁) → Set₁
Eval B = isEquiv (λ (s : Γ B) → s ₀)

Local : Set₁ → Set₁
Local X = Eval (const X)

𝒞 : Set₂
𝒞 = Σ Set₁ Local

El : 𝒞 → Set₁
El = fst

-- We only put local types in our auxiliary classifiers. Their identities
-- are determined by the underlying types, with the stated computation.
identify : {U V : 𝒞} → El U ≡ El V → U ≡ V
identify {U} {V} p = pair p (equiv-prop _ _)

identify-β : {U V : 𝒞} (p : El U ≡ El V) → ap El (identify {U} {V} p) ≡ p
identify-β {U} {V} p = pair-β {P = Local} {u = snd U} p (equiv-prop _ (snd V))

Good : (I → Set₁) → Set₁
Good B = (k : I) → Eval (λ j → B (k ∨ j))

-- A line of families passes the same test after substituting ANY
-- section over the shifted base.
Display : (B : I → Set₁) → ((i : I) → B i → 𝒞) → Set₁
Display B D = (k : I) (s : Γ (λ j → B (k ∨ j))) → Eval (λ j → El (D (k ∨ j) (s j)))

plain : Good B → Eval B
plain {B} g = tr (λ f → Eval (λ j → B (f j))) (funext unitˡ) (g ₀)

along : {D : (i : I) → B i → 𝒞} → Display B D →
        (s : Γ B) → Good (λ i → El (D i (s i)))
along d s k = d k (λ j → s (k ∨ j))

shift : (D : (i : I) → B i → 𝒞) → Display B D → (k : I) →
        Display (λ j → B (k ∨ j)) (λ j → D (k ∨ j))
shift {B} D d k l = tr test (funext (assoc k l)) (d (k ∨ l))
  where
  test : (I → I) → Set₁
  test f = (s : (j : I) → B (f j)) → Eval (λ j → El (D (f j) (s j)))

-- Closure under sums and fixed-domain products. In each case the
-- forward map of the composite is literally evaluation at ₀.
eval-Σ : (B : I → Set₁) (D : (i : I) → B i → Set₁) →
         Eval B → ((s : Γ B) → Eval (λ i → D i (s i))) →
         Eval (λ i → Σ (B i) (D i))
eval-Σ B D g h = snd (split B D then
  extend ((λ s → s ₀) , g) (D ₀) (λ s → (λ t → t ₀) , h s))

eval-Π : (P : I → X → Set₁) → ((x : X) → Eval (λ i → P i x)) →
         Eval (λ i → (x : X) → P i x)
eval-Π P g = snd (
  iso (λ f x i → f i x) (λ t i x → t x i) (λ _ → refl) (λ _ → refl) then
  Π-equiv (λ x → (λ s → s ₀) , g x))

-- The path from a constant function is normalised on constants. We
-- will need this computation at the far end of a cone.
flatten : Local X → (f : I → X) → const (f ₀) ≡ f
flatten h f = ap fst (irrelevant (h (f ₀)) (const (f ₀) , refl) (f , refl))

flatten-β : (h : Local X) (x : X) → flatten h (const x) ≡ refl
flatten-β h x = ap (ap fst) (snd (paths (h x) (const x , refl) (const x , refl)) refl)

pull-local : (P : X → Set₁) → Local X → ((x : X) → Local (P x)) →
             (s : I → X) → Eval (λ i → P (s i))
pull-local P h k s = tr (λ f → Eval (λ i → P (f i))) (flatten h s) (k (s ₀))

local-Σ : (P : X → Set₁) → Local X → ((x : X) → Local (P x)) → Local (Σ X P)
local-Σ P h k = eval-Σ _ (const P) h (pull-local P h k)

local-Π : (P : X → Set₁) → ((x : X) → Local (P x)) → Local ((x : X) → P x)
local-Π P = eval-Π (const P)

local-unit : Local 𝟙
local-unit = invertible (λ s → s ₀) const (λ _ → refl) (λ _ → refl)

-- The only use of uniformity: interpreting a small label in 𝒞.
code : Uniformity → Set → 𝒞
code u A = Lift A , invertible (λ s → s ₀) const
  (λ s → ap (λ f i → up (f i)) (constant (λ i → down (s i))))
  (λ _ → refl)
  where
  constant : (f : I → A) → const (f ₀) ≡ f
  constant f = let p = snd (fst (u A f)) in inv (ap (λ g → const (g ₀)) p) ∙ p

-- An arbitrary field supported at ₀. We need no extension principle
-- for P itself, nor a decision procedure for the guard D.
module Support (D : I → Set₁) (only : (i : I) → D i → i ≡ ₀)
               (P : (i : I) → D i → Set₁) where
  private
    F : I → Set₁
    F i = (d : D i) → P i d

    write : F ₀ → Γ F
    write x i d = tr F (inv (only i d)) x d

    readback : (s : Γ F) (i : I) (p : ₀ ≡ i) (d : D i) → tr F p (s ₀) d ≡ s i d
    readback s _ refl d = refl

  supported : Eval F
  supported = invertible (λ s → s ₀) write
    (λ s → funext (λ i → funext (λ d → readback s i (inv (only i d)) d)))
    (λ x → funext (λ d → ap (λ p → tr F p x d) (thin _ refl)))
