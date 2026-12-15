{-# OPTIONS --without-K #-}

module Interval where

open import HoTT

-- Only the indicated laws of a bounded join semilattice are used.
-- In particular the guard i ≡ ₀ need not have a small presentation.
record Interval : Set₂ where
  infixl 6 _∨_
  field
    I      : Set₁
    ₀ ₁    : I
    apart  : ₁ ≡ ₀ → 𝟘
    thin   : {i j : I} → isProp (i ≡ j)
    _∨_    : I → I → I
    unitˡ  : (i : I) → ₀ ∨ i ≡ i
    unitʳ  : (i : I) → i ∨ ₀ ≡ i
    topˡ   : (i : I) → ₁ ∨ i ≡ ₁
    topʳ   : (i : I) → i ∨ ₁ ≡ ₁
    assoc  : (i j k : I) → (i ∨ j) ∨ k ≡ i ∨ (j ∨ k)
    bottom : (i j : I) → i ∨ j ≡ ₀ → j ≡ ₀

  Uniformity : Set₁
  Uniformity = (X : Set) → isEquiv (const {A = X} {B = I})
