{-# OPTIONS --without-K #-}

open import Interval
module SST (J : Interval) (uniform : Interval.Uniformity J) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Stage J

-- Interpret small classifiers in the auxiliary ones. Each extension
-- uses the small presentation *before* adjoining the next family.
record Interpretation (S : Stage) : Set₂ where
  open Stage S
  field
    Classifier : Set₁
    read : Classifier → Y
    small : (a : Classifier) → K⁺ (read a)

  -- Clients reindex with this equivalence, never by unfolding the
  -- contraction of every based row in its construction.
  opaque
    present : (a : Classifier) → Small (N (read a))
    present a = Next.smallN S (read a) (small a)

  Boundary : Classifier → Set
  Boundary a = fst (present a)

  decode : (a : Classifier) → Boundary a ≃ N (read a)
  decode a = snd (present a)

module _ (S : Stage) (R : Interpretation S) where
  open Interpretation R
  open Stage S

  private
    extend-by : (a : Classifier) → (Boundary a → Set) → N (read a) → 𝒞
    extend-by a G b = code uniform (G (from (decode a) b))

  advance : Interpretation (Next.step S)
  advance = record
    { Classifier = Σ Classifier (λ a → Boundary a → Set)
    ; read = λ { (a , G) → read a , extend-by a G }
    ; small = λ { (a , G) → small a , (λ b → G (from (decode a) b) , lift-equiv) }
    }

vertices : Interpretation start
vertices = record
  { Classifier = Set
  ; read = λ X → ⋆ , (λ _ → code uniform X)
  ; small = λ X → ⋆ , (λ _ → X , lift-equiv)
  }

interpret : (n : ℕ) → Interpretation (stage n)
interpret zero = vertices
interpret (suc n) = advance (stage n) (interpret n)

-- The public tower. Dimension zero is the type of small vertex types.
F : ℕ → Set₁
F n = Interpretation.Classifier (interpret n)

m : (n : ℕ) → F n → Set
m n = Interpretation.Boundary (interpret n)

drop : (n : ℕ) → F (suc n) → F n
drop n = fst

extension : (n : ℕ) → F (suc n) ≃ Σ (F n) (λ a → m n a → Set)
extension n = id-equiv

projection : (n : ℕ) (w : F (suc n)) → fst (to (extension n) w) ≡ drop n w
projection n w = refl

-- The internal sequential limit. The links are paths of classifiers;
-- there is no truncation of the labels or of the links.
SemiSimplicialType : Set₁
SemiSimplicialType = Σ ((n : ℕ) → F n) (λ a → (n : ℕ) → drop n (a (suc n)) ≡ a n)
