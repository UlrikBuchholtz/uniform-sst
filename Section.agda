{-# OPTIONS --without-K #-}

open import Interval
module Section (J : Interval) where

open import HoTT
open Interval.Interval J
open import Lines J
open import Cone J

private
  -- Collect a whole family of guarded labels at the unique index
  -- (₀ , refl). Path induction supplies the inverse.
  collect : (P : (i : I) → i ≡ ₀ → Set₁) →
            ((i : I) (q : i ≡ ₀) → P i q) ≃ P ₀ refl
  collect P = iso (λ s → s ₀ refl) spread (λ s → funext (λ i → funext (recover s i))) (λ _ → refl)
    where
    spread : P ₀ refl → (i : I) (q : i ≡ ₀) → P i q
    spread y _ refl = y

    recover : (s : (i : I) (q : i ≡ ₀) → P i q) (i : I) (q : i ≡ ₀) →
              spread (s ₀ refl) i q ≡ s i q
    recover s _ refl = refl

  at-end : {X : Set₁} → Local X → (I → X) ≃ X
  at-end h = iso (λ f → f ₁) const
    (λ f → inv (ap (λ g → const (g ₁)) (flatten h f)) ∙ flatten h f)
    (λ _ → refl)

  compute : {U V : 𝒞} (p : U ≡ V) → tr El p ≡ tr (λ T → T) (ap El p)
  compute refl = refl

module Rule (d : Data) where
  open Data d
  open Build d

  opaque
    unfolding Build.endpoint
    end-β : (b : B ₁) → tr El (happly endpoint b) ≡ to (terminal b)
    end-β b = ap (tr El) (happly (funext-β p) b) ∙ compute (p b) ∙
      ap (tr (λ T → T)) (identify-β {A ₁ b} {E b} (ua (terminal b))) ∙ ua-β (terminal b)
      where
      p : (x : B ₁) → A ₁ x ≡ E x
      p x = identify (ua (terminal x))

  module At (s : Γ B) where
    open Over s

    -- Replace the chosen rows by the actual restrictions of s once,
    -- simultaneously at both ends. This is where based uniqueness
    -- matters: the equality at ₁ must compute the specified endpoint.
    Rows : Set₁
    Rows = (i : I) → fibre (first i) (s i)

    Coherent : Rows → Set₁
    Coherent u = Σ ((i : I) → last i (fst (u i)) ≡ s ₁) λ p →
      (view (fst (u ₀)) refl ≡ (s , p ₀)) × (finish (u ₁) ≡ p ₁)

    aligned : Coherent (λ i → choose i (s i))
    aligned = tr Coherent (funext (λ i → inv (snd (based i (s i)) (row i))))
      (tip , view-β , finish-β)

    Y : I → Set₁
    Y i = Label (end i (s i))

    ordinary : Γ Y ≃ Label (s ₁)
    ordinary = Π-equiv (λ i → move Label (fst aligned i)) then at-end (snd (E (s ₁)))

    agree : (f : Γ Y) → extra ₀ (s ₀) (f ₀) refl ≡ H s (to ordinary f)
    agree f =
      ap (λ z → read z (f ₀)) (fst (snd aligned)) ∙
      ap (H s) (happly (flatten (snd (E (s ₁))) (λ i → tr Label (fst aligned i) (f i))) ₁)

    Sections : Set₁
    Sections = (i : I) → El (A i (s i))

    Pairs : Set₁
    Pairs = Σ (Label (s ₁)) (λ y → El (H s y))

    -- First exchange Π and Σ. The local coordinate can be read at ₁,
    -- the remaining coordinate at ₀.
    opaque
      unfolding Build.A Build.terminal
      section : Sections ≃ Pairs
      section = split Y (λ i → Guard i (s i)) then
        extend ordinary (λ y → El (H s y)) (λ f →
          collect (λ i q → El (extra i (s i) (f i) q)) then move El (agree f))

      reads-end : (v : Sections) → tr El (happly endpoint (s ₁)) (v ₁) ≡ fst (to section v)
      reads-end v = happly (end-β (s ₁)) (v ₁) ∙
        ap (λ p → tr Label p (fst (v ₁))) (snd (snd aligned))
