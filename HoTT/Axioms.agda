{-# OPTIONS --without-K #-}

module HoTT.Axioms where

open import HoTT.Base

postulate
  funext-axiom : ∀ {a b} {A : Set a} {P : A → Set b} {s t : (x : A) → P x} →
                 isEquiv (happly {s = s} {t = t})

  univalence : ∀ {a} {A B : Set a} → isEquiv (idtoeqv {A = A} {B = B})
