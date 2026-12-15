# Semi-simplicial types from uniformity

This is a self-contained Agda construction of the tower of small
semi-simplicial types and its type of compatible sequences. Start with
[SST.agda](SST.agda). Given an interval `J` and uniformity for it, the
public definitions satisfy these equations by computation:

```agda
F 0         = Set
F (suc n)   = Σ (F n) (λ a → m n a → Set)
drop n      = fst
```

Here `F n : Set₁` classifies data through dimension `n`, and `m n a : Set`
is the boundary for the next family. The index `n` is an internal natural
number. `SemiSimplicialType : Set₁` consists of a sequence `a n : F n`
with paths `drop n (a (suc n)) ≡ a n`.

## Check and audit

With Agda 2.9.0, run from this directory:

```sh
agda Everything.agda --no-default-libraries
```

The only external imports are Agda's universe levels and built-in natural
numbers. All modules use `--without-K`. The two postulates are together in
[HoTT/Axioms.agda](HoTT/Axioms.agda): `happly` and `idtoeqv` are
equivalences. [HoTT/Base.agda](HoTT/Base.agda) defines these maps and
equivalences by contractible fibres. [HoTT.agda](HoTT.agda) derives the
computation rules and the elementary lemmas used below. `opaque` limits
unfolding during type checking; every such definition has a checked body.

The additional hypothesis is an **explicit parameter**. [Interval.agda](Interval.agda)
lists the laws used of a bounded join semilattice `I : Set₁` with distinct
endpoints. `Uniformity` says that for every `X : Set`, the constants map
`X → (I → X)` is an equivalence. This includes higher paths. The one use
of this hypothesis is `Lines.code`, which makes a small type into a local
label. No small presentation of `I` or of its equality predicates is required.

### From univalent parametricity

Jem Lord’s [*Easy Parametricity* (22 July 2026 draft, Definition 4.2.1)][lord]
calls a universe univalently parametric if it is univalent and
superconnected. We already assume univalence. The remaining hypothesis
is that `const : X → (Set → X)` is an equivalence for every `X : Set`.

Take `I = Ω`, the small propositions ordered by reverse implication.
Then `₀` is truth, `₁` is falsity, and join is conjunction. By univalence,
paths in `Ω` are equivalences of the underlying types. These form a
proposition: maps into a proposition form a proposition by Π-closure,
and `isEquiv` is propositional. This proves `Ω-set` in [HoTT.agda](HoTT.agda).
The interval laws follow by propositional extensionality.
We use reverse implication to avoid the HIT for disjunction.

The inclusion `Ω → Set` has a retraction `A ↦ isContr A`: a proposition
is contractible exactly when it holds. Thus any `f : Ω → X` extends to
`A ↦ f (isContr A)` on `Set`. Superconnectedness makes the extension
constant. Restricting back gives `const (f ₀) ≡ f`, so evaluation at `₀`
is inverse to constants. [Parametricity.agda](Parametricity.agda) checks
both `propositions : Interval` and `uniform : UPA → Interval.Uniformity propositions`.

[lord]: https://raw.githubusercontent.com/jem-lord/public-paper-drafts/refs/heads/main/easy-parametricity-2026-07-22.pdf

## How a section shares faces

Fix a vertex `x`. For a graph `(X , E)`, the idea is to let the remaining
vertices vary along the line

```text
i ↦ Σ (y : X), ((i ≡ ₀) → E (x , y)).
```

A section gives a vertex `y` and an edge from `x` to `y`: the vertex
coordinate is constant by uniformity, and the other coordinate is read
at `(₀ , refl)`. At `₁` only `y` remains. Thus two sections and an edge
between their final values give three vertices and precisely the three
edges of a triangle. In higher dimensions `y` itself depends on a
boundary. The work is to carry those dependencies through the same step.

The decomposition into a vertex and a “displayed” tail is also central
to Kolomatskaia and Shulman’s approach in [*Displayed type theory and
semi-simplicial types*][ks].

[ks]: https://doi.org/10.1017/S096012952510025X

### Reading the construction

1. [Lines.agda](Lines.agda) packages local types as `𝒞`. `Good B` tests
   evaluation at `₀` after every shift `j ↦ k ∨ j`. `Display` does the
   same for a family over a section of the shifted base.
2. [Rows.agda](Rows.agda) constructs the unique based continuation `choose`
   of a boundary. [Cone.agda](Cone.agda) uses its end for the ordinary
   label and asks for a cone label only under `i ≡ ₀`. `vertical` varies
   the line parameter; `horizontal` varies the input at a fixed parameter.
3. [Stage.agda](Stage.agda) gives the recursion. Look first at `Stage.N`:
   the next boundary is a first vertex, a section over the proper faces
   of the tail, and a filler for the whole tail. `Next.step` renews the
   two line tests. `Next.smallN` replaces the large section type by its
   value at `₀`, so smallness is propagated only at that end.
4. [SST.agda](SST.agda) interprets small data in the auxiliary classifiers.
   The auxiliary construction uses local labels from the outset, so it
   always has a contractible type of based continuations. This removes
   the extra endpoint pin used for arbitrary lines in the original
   construction. Computing a small presentation *before* adjoining the
   next family makes the extension equivalence the identity.

### Checking what the tower classifies

- [Section.agda](Section.agda) proves the section rule: for a fixed
  boundary section `s`, a label section is equivalent to an ordinary
  label `y` and a cone label in `H s y`. `reads-end` verifies that the
  ordinary coordinate is transport along the **chosen** endpoint path.
- [Simplex.agda](Simplex.agda) uses this rule at variable dimension to
  identify the recursive whole simplex with a boundary and its filler.
  [Faces.agda](Faces.agda) constructs the individual face maps and proves
  `dᵢ dⱼ₊₁ = dⱼ dᵢ` for `i ≤ j`, also on the small presentations.
- [Reference.agda](Reference.agda) gives the ordinary finite telescopes.
  [Comparison.agda](Comparison.agda) compares matching types and classifiers
  through tetrahedra (`e₃ : F 3 ≃ Three`), including the action on each
  new filler family. To audit the shared slots, follow `Ray.vertex` in
  [Triangles.agda](Triangles.agda), `Around` in [Blocks.agda](Blocks.agda),
  then `selected` and `slots-agree` in [Tetrahedra.agda](Tetrahedra.agda).
  Both equalities hold by computation.

## AI usage declaration

This development was created with the help of GPT-6.3 Astra.
