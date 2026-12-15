{-# OPTIONS --safe --without-K #-}

module HoTT.Base where

open import Agda.Primitive public using (Level; _⊔_)
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

infixr 4 _,_
infixr 3 _×_
infix  2 _≡_ _≃_
infixr 5 _∙_

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public

record 𝟙 {a : Level} : Set a where
  constructor ⋆

data 𝟘 : Set where

record Lift (A : Set) : Set₁ where
  constructor up
  field down : A
open Lift public

data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x

private
  variable
    a b : Level
    A : Set a
    B : Set b
    x y z : A

_×_ : Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

abort : 𝟘 → A
abort ()

const : A → B → A
const x _ = x

inv : x ≡ y → y ≡ x
inv refl = refl

_∙_ : x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

ap : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl

tr : (P : A → Set b) {x y : A} → x ≡ y → P x → P y
tr P refl u = u

isContr : Set a → Set a
isContr A = Σ A (λ x → (y : A) → x ≡ y)

isProp : Set a → Set a
isProp A = (x y : A) → x ≡ y

isSet : Set a → Set a
isSet A = (x y : A) → isProp (x ≡ y)

Ω : Set₁
Ω = Σ Set isProp

holds : Ω → Set
holds = fst

fibre : {A : Set a} {B : Set b} → (A → B) → B → Set (a ⊔ b)
fibre {A = A} f y = Σ A (λ x → f x ≡ y)

isEquiv : {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
isEquiv {B = B} f = (y : B) → isContr (fibre f y)

_≃_ : Set a → Set b → Set (a ⊔ b)
A ≃ B = Σ (A → B) isEquiv

module _ {P : A → Set b} where
  apd : (s : (x : A) → P x) {x y : A} (p : x ≡ y) → tr P p (s x) ≡ s y
  apd s refl = refl

  happly : {s t : (x : A) → P x} → s ≡ t → (x : A) → s x ≡ t x
  happly refl x = refl

  pair : {x y : A} {u : P x} {v : P y} (p : x ≡ y) →
         tr P p u ≡ v → (x , u) ≡ (y , v)
  pair refl refl = refl

  pair-β : {x y : A} {u : P x} {v : P y} (p : x ≡ y) (q : tr P p u ≡ v) →
           ap fst (pair {u = u} p q) ≡ p
  pair-β refl refl = refl

cancel : (p : x ≡ y) → inv p ∙ p ≡ refl
cancel refl = refl

singleton : (x : A) → isContr (Σ A λ y → y ≡ x)
singleton x = (x , refl) , λ { (_ , refl) → refl }

retract : (f : A → B) (g : B → A) → ((x : A) → g (f x) ≡ x) →
          isContr B → isContr A
retract f g h (y , c) = g y , λ x → ap g (c (f x)) ∙ h x

to : A ≃ B → A → B
to e = fst e

opaque
  from : A ≃ B → B → A
  from e y = fst (fst (snd e y))

id-equiv : A ≃ A
id-equiv = (λ x → x) , singleton

idtoeqv : {A B : Set a} → A ≡ B → A ≃ B
idtoeqv refl = id-equiv
