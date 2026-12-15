{-# OPTIONS --without-K #-}

open import Interval
module Rows (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J

-- Above i the line B has rows j ↦ B (i ∨ j). A based row includes
-- the path identifying its start with the given boundary b.
module RowsOf (B : I → Set₁) (good : Good B) (local : Local (B ₁)) where
  Row : I → Set₁
  Row i = Γ (λ j → B (i ∨ j))

  first : (i : I) → Row i → B i
  first i t = tr B (unitʳ i) (t ₀)

  last : (i : I) → Row i → B ₁
  last i t = tr B (topʳ i) (t ₁)

  based : (i : I) → isEquiv (first i)
  based i = adjust (unitʳ i)
    where
    adjust : {k : I} (p : i ∨ ₀ ≡ k) → isEquiv (λ (t : Row i) → tr B p (t ₀))
    adjust refl = good i

  choose : (i : I) (b : B i) → fibre (first i) b
  choose i b = fst (based i b)

  -- Two changes of coordinates, with their computations on rows cut
  -- out of a section s. Abstract the shift f before path induction.
  -- Only paths of indices, never paths of labels, are thin.
  View : B ₁ → Set₁
  View b = Σ (Γ B) (λ s → b ≡ s ₁)

  private
    loop : (r : ₁ ≡ ₁) (x : B ₁) → tr B r x ≡ x
    loop r x = ap (λ q → tr B q x) (thin r refl)

    loop-β : (r : ₁ ≡ ₁) (s : Γ B) → loop r (s ₁) ≡ apd s r
    loop-β r s = step r (thin r refl)
      where
      step : (q : ₁ ≡ ₁) (p : q ≡ refl) → ap (λ u → tr B u (s ₁)) p ≡ apd s q
      step _ refl = refl

    paste : {a b c : B ₁} (p : a ≡ b) (q : b ≡ b) (r : c ≡ b) →
            q ≡ refl → (p ∙ q ∙ inv r) ∙ r ≡ p
    paste refl _ refl refl = refl

    unshift : {f : I → I} → f ≡ (λ j → j) → (r : f ₁ ≡ ₁) →
              (t : Γ (λ j → B (f j))) → View (tr B r (t ₁))
    unshift refl r t = t , loop r (t ₁)

    unshift-β : {f : I → I} (p : f ≡ (λ j → j)) (r : f ₁ ≡ ₁) (s : Γ B) →
                unshift p r (λ j → s (f j)) ≡ (s , apd s r)
    unshift-β refl r s = ap (λ q → s , q) (loop-β r s)

    straight : {f : I → I} → f ≡ const ₁ → (r : f ₁ ≡ ₁) (l : f ₀ ≡ ₁) →
               (t : Γ (λ j → B (f j))) → tr B r (t ₁) ≡ tr B l (t ₀)
    straight refl r l t = loop r (t ₁) ∙ inv (happly (flatten local t) ₁) ∙ inv (loop l (t ₀))

    straight-β : {f : I → I} (p : f ≡ const ₁) (r : f ₁ ≡ ₁) (l : f ₀ ≡ ₁) (s : Γ B) →
                 straight p r l (λ j → s (f j)) ∙ apd s l ≡ apd s r
    straight-β refl r l s =
      ap (λ q → straight refl r l (const (s ₁)) ∙ q) (inv (loop-β l s)) ∙
      paste (loop r (s ₁)) _ (loop l (s ₁))
        (ap (λ p → inv (happly p ₁)) (flatten-β local (s ₁))) ∙
      loop-β r s

  view : {i : I} (t : Row i) → i ≡ ₀ → View (last i t)
  view t refl = unshift (funext unitˡ) (topʳ ₀) t

  finish : {b : B ₁} (u : fibre (first ₁) b) → last ₁ (fst u) ≡ b
  finish (t , p) = straight (funext topˡ) (topʳ ₁) (unitʳ ₁) t ∙ p

  module Over (s : Γ B) where
    row : (i : I) → fibre (first i) (s i)
    row i = (λ j → s (i ∨ j)) , apd s (unitʳ i)

    tip : (i : I) → last i (fst (row i)) ≡ s ₁
    tip i = apd s (topʳ i)

    view-β : view (fst (row ₀)) refl ≡ (s , tip ₀)
    view-β = unshift-β (funext unitˡ) (topʳ ₀) s

    finish-β : finish (row ₁) ≡ tip ₁
    finish-β = straight-β (funext topˡ) (topʳ ₁) (unitʳ ₁) s
