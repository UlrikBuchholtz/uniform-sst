{-# OPTIONS --without-K #-}

module HoTT where

open import HoTT.Base public
open import HoTT.Axioms public

private
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c

-- Inverses and the computation rules of the two axioms.
module _ (e : A ≃ B) where
  opaque
    unfolding from
    ret : (x : A) → from e (to e x) ≡ x
    ret x = ap fst (snd (snd e (to e x)) (x , refl))

    sec : (y : B) → to e (from e y) ≡ y
    sec y = snd (fst (snd e y))

module _ {P : A → Set b} {s t : (x : A) → P x} where
  funext : ((x : A) → s x ≡ t x) → s ≡ t
  funext h = fst (fst (funext-axiom h))

  funext-β : (h : (x : A) → s x ≡ t x) → happly (funext h) ≡ h
  funext-β h = snd (fst (funext-axiom h))

ua : {A B : Set a} → A ≃ B → A ≡ B
ua e = fst (fst (univalence e))

ua-β : {A B : Set a} (e : A ≃ B) → tr (λ X → X) (ua e) ≡ to e
ua-β {a} e = compute (ua e) ∙ ap to (snd (fst (univalence e)))
  where
  compute : {X Y : Set a} (p : X ≡ Y) → tr (λ T → T) p ≡ to (idtoeqv p)
  compute refl = refl

-- Uniqueness in contractible types.
paths : isContr A → (x y : A) → isContr (x ≡ y)
paths (z , h) x y = (inv (h x) ∙ h y) , λ { refl → cancel (h x) }

irrelevant : isContr A → isProp A
irrelevant c x y = fst (paths c x y)

-- Propositions and their closure properties.
prop-set : isProp A → isSet A
prop-set h x y = irrelevant (paths (x , h x) x y)

Π-prop : {P : A → Set b} → ((x : A) → isProp (P x)) → isProp ((x : A) → P x)
Π-prop h f g = funext (λ x → h x (f x) (g x))

Σ-prop : {P : A → Set b} → isProp A → ((x : A) → isProp (P x)) → isProp (Σ A P)
Σ-prop h k (x , u) (y , v) = pair (h x y) (k y _ v)

prop-via : A ≃ B → isProp B → isProp A
prop-via e h x y = inv (ret e x) ∙ ap (from e) (h (to e x) (to e y)) ∙ ret e y

prop-prop : isProp (isProp A)
prop-prop h k = Π-prop (λ x → Π-prop (prop-set h x)) h k

contr-prop : isProp (isContr A)
contr-prop (x , h) (y , k) = pair (h y) (funext (λ z → irrelevant (paths (x , h) y z) _ _))

equiv-prop : {f : A → B} → isProp (isEquiv f)
equiv-prop = Π-prop (λ _ → contr-prop)

-- A two-sided inverse suffices. The fibre of f at y is a retract of
-- the fibre of g ∘ f at g y, and the latter is a singleton.
module _ (f : A → B) (g : B → A)
         (h : (x : A) → g (f x) ≡ x) (k : (y : B) → f (g y) ≡ y) where
  private
    decode : {u v : B} → g u ≡ g v → u ≡ v
    decode {u} {v} p = inv (k u) ∙ ap f p ∙ k v

    recover : {u v : B} (p : u ≡ v) → decode (ap g p) ≡ p
    recover {u} refl = cancel (k u)

    large : (y : B) → isContr (Σ A λ x → g (f x) ≡ g y)
    large y = tr (λ t → isContr (fibre t (g y))) (inv (funext h)) (singleton (g y))

  invertible : isEquiv f
  invertible y = retract
    (λ z → fst z , ap g (snd z))
    (λ z → fst z , decode (snd z))
    (λ z → ap (λ p → fst z , p) (recover (snd z)))
    (large y)

  iso : A ≃ B
  iso = f , invertible

infixr 1 _then_

reverse : A ≃ B → B ≃ A
reverse e = iso (from e) (to e) (sec e) (ret e)

_then_ : A ≃ B → B ≃ C → A ≃ C
e then d = iso (λ x → to d (to e x)) (λ z → from e (from d z))
  (λ x → ap (from e) (ret d (to e x)) ∙ ret e x)
  (λ z → ap (to d) (sec e (from d z)) ∙ sec d z)

-- Paths in a subtype are paths of the underlying elements.
module _ {P : A → Set b} (h : (x : A) → isProp (P x)) where
  private
    lift-path : {u v : Σ A P} → fst u ≡ fst v → u ≡ v
    lift-path {u} {v} p = pair p (h (fst v) _ (snd v))

    recover-path : {u v : Σ A P} (p : u ≡ v) → lift-path (ap fst p) ≡ p
    recover-path {x , r} refl =
      ap (pair {P = P} {u = r} refl) (prop-set (h x) r r (h x r r) refl)

  subtype-paths : (u v : Σ A P) → (u ≡ v) ≃ (fst u ≡ fst v)
  subtype-paths u v = iso (ap fst) lift-path recover-path
    (λ p → pair-β {P = P} {u = snd u} p (h (fst v) _ (snd v)))

-- Small propositions. By univalence, paths in Ω are equivalences.
Ω-paths : (P Q : Ω) → (P ≡ Q) ≃ (holds P ≃ holds Q)
Ω-paths P Q = subtype-paths (λ _ → prop-prop) P Q then (idtoeqv , univalence)

-- Both the map into Q and the proof that it is an equivalence are unique.
Ω-set : isSet Ω
Ω-set P Q = prop-via (Ω-paths P Q)
  (Σ-prop (Π-prop (λ _ → snd Q)) (λ _ → equiv-prop))

prop-ext : {P Q : Ω} → (holds P → holds Q) → (holds Q → holds P) → P ≡ Q
prop-ext {P} {Q} f g = from (Ω-paths P Q) (iso f g (λ x → snd P _ x) (λ y → snd Q _ y))

⊤ ⊥ : Ω
⊤ = 𝟙 , (λ _ _ → refl)
⊥ = 𝟘 , (λ x → abort x)

_∧_ : Ω → Ω → Ω
P ∧ Q = (holds P × holds Q) , Σ-prop (snd P) (λ _ → snd Q)

-- Small propositions are a retract of the small universe.
reflect : Set → Ω
reflect A = isContr A , contr-prop

fixes : (P : Ω) → reflect (holds P) ≡ P
fixes P = prop-ext fst (λ x → x , snd P x)

move : (P : A → Set b) {x y : A} (p : x ≡ y) → P x ≃ P y
move {A = A} P p = tr P p , proof p
  where
  proof : {x y : A} (q : x ≡ y) → isEquiv (tr P q)
  proof refl = singleton

pre : (e : A ≃ B) → (B → C) ≃ (A → C)
pre e = iso (λ f x → f (to e x)) (λ g y → g (from e y))
  (λ f → funext (λ y → ap f (sec e y)))
  (λ g → funext (λ x → ap g (ret e x)))

module _ {P : A → Set b} {Q : A → Set c} (d : (x : A) → P x ≃ Q x) where
  Π-equiv : ((x : A) → P x) ≃ ((x : A) → Q x)
  Π-equiv = iso (λ f x → to (d x) (f x)) (λ g x → from (d x) (g x))
    (λ f → funext (λ x → ret (d x) (f x)))
    (λ g → funext (λ x → sec (d x) (g x)))

  fibres : Σ A P ≃ Σ A Q
  fibres = iso
    (λ { (x , u) → x , to (d x) u })
    (λ { (x , v) → x , from (d x) v })
    (λ { (x , u) → ap (λ z → x , z) (ret (d x) u) })
    (λ { (x , v) → ap (λ z → x , z) (sec (d x) v) })

-- Changing the base. Defining the inverse via the contracted fibre
-- avoids any need for a triangle law on a chosen quasi-inverse.
module _ (e : A ≃ B) (Q : B → Set c) where
  private
    pull : (y : B) → Q y → fibre (to e) y → Σ A (λ x → Q (to e x))
    pull y v (x , p) = x , tr Q (inv p) v

    push : Σ A (λ x → Q (to e x)) → Σ B Q
    push (x , u) = to e x , u

    back : (y : B) (v : Q y) (z : fibre (to e) y) → push (pull y v z) ≡ (y , v)
    back _ v (x , refl) = refl

  reindex : Σ A (λ x → Q (to e x)) ≃ Σ B Q
  reindex = iso push
    (λ { (y , v) → pull y v (fst (snd e y)) })
    (λ { (x , u) → ap (pull (to e x) u) (snd (snd e (to e x)) (x , refl)) })
    (λ { (y , v) → back y v (fst (snd e y)) })

  extend : {P : A → Set b} → ((x : A) → P x ≃ Q (to e x)) → Σ A P ≃ Σ B Q
  extend d = fibres d then reindex

infixr 4 _×-equiv_
_×-equiv_ : ∀ {d} {D : Set d} → A ≃ B → C ≃ D → A × C ≃ B × D
e ×-equiv f = extend e (λ _ → _) (λ _ → f)

module _ (P : A → Set b) (x : A) (c : isContr A) where
  private
    h : (y : A) → x ≡ y
    h = irrelevant c x

    normal : h x ≡ refl
    normal = snd (paths c x x) refl

  at : ((y : A) → P y) ≃ P x
  at = iso (λ s → s x) (λ u y → tr P (h y) u)
    (λ s → funext (λ y → apd s (h y)))
    (λ u → ap (λ p → tr P p u) normal)

split : (P : A → Set b) (Q : (x : A) → P x → Set c) →
        ((x : A) → Σ (P x) (Q x)) ≃ Σ ((x : A) → P x) (λ s → (x : A) → Q x (s x))
split P Q = iso (λ s → (λ x → fst (s x)) , (λ x → snd (s x)))
  (λ z x → fst z x , snd z x) (λ _ → refl) (λ _ → refl)

-- Smallness carries a presentation across universes, not an equality
-- of codes in a larger universe.
Small : Set₁ → Set₁
Small X = Σ Set (λ T → T ≃ X)

small-Σ : {X : Set₁} (P : X → Set₁) → Small X → ((x : X) → Small (P x)) → Small (Σ X P)
small-Σ P (T , e) h = (Σ T λ t → fst (h (to e t))) , extend e P (λ t → snd (h (to e t)))

lift-equiv : {X : Set} → X ≃ Lift X
lift-equiv = iso up down (λ _ → refl) (λ _ → refl)
