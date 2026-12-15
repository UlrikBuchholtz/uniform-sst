{-# OPTIONS --without-K #-}

module Parametricity where

open import HoTT
open HoTT public using (Ω; holds; reflect; fixes)
open import Interval

-- Lord, Easy Parametricity, Definition 4.2.1. Univalence is already
-- assumed in HoTT.Axioms; this is superconnectedness of Set.
UPA : Set₁
UPA = (X : Set) → isEquiv (const {A = X} {B = Set})

-- In the reverse implication order, conjunction is join.
propositions : Interval
propositions = record
  { I = Ω
  ; ₀ = ⊤
  ; ₁ = ⊥
  ; apart = λ p → tr holds (inv p) ⋆
  ; thin = λ {P} {Q} → Ω-set P Q
  ; _∨_ = _∧_
  ; unitˡ = λ P → prop-ext snd (λ x → ⋆ , x)
  ; unitʳ = λ P → prop-ext fst (λ x → x , ⋆)
  ; topˡ = λ P → prop-ext fst abort
  ; topʳ = λ P → prop-ext snd abort
  ; assoc = λ P Q R → prop-ext (λ { ((x , y) , z) → x , y , z })
                               (λ { (x , y , z) → (x , y) , z })
  ; bottom = λ P Q p → prop-ext (const ⋆) (λ _ → snd (tr holds (inv p) ⋆))
  }

uniform : UPA → Interval.Uniformity propositions
uniform u X = invertible const (λ f → f ⊤) (λ _ → refl) constant
  where
  constant : (f : Ω → X) → const (f ⊤) ≡ f
  constant f =
    let (x , p) = fst (u X (λ A → f (reflect A)))
        h = λ P → happly p (holds P) ∙ ap f (fixes P)
    in funext (λ P → inv (h ⊤) ∙ h P)
