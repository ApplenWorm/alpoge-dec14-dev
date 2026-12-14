import P.M19081

noncomputable section

open MvPolynomial Topology w341306
open Filter hiding map

namespace w675311

abbrev v288669 (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev w915440 (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → v288669 N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def v609327 (I : Ideal (v288669 N A)) : Ideal (v288669 N A) where
  carrier := {f | v795985 I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, w573381⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ w573381)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → v288669 N A) : Ideal (v288669 N A) := Ideal.span (Set.range G)

def w910061 {B : Type} [CommRing B] (φ : A →+* B) (G : J → v288669 N A) : J → v288669 N B := fun j => map φ (G j)

def w662836 (I : Ideal (v288669 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def w012146 (I : Ideal (v288669 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = v466447 I φ x

def Val (e : ℕ) (γ : w915440 N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def v589840 (c : ℕ) (G : J → v288669 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), w662836 (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (v015178 G ι κ) ≠ 0

def w802996 (c : ℕ) (G : J → v288669 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  w662836 (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : v288669 N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * v015178 G ι κ) ≠ 0

def w678714 (I : Ideal (v288669 N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, w662836 I φ x → ∑ i, l i * x i = 0) → l = 0

def w128340 (n d a b : ℕ) (G : J → v288669 N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ w802996 (N - (n + 1)) G ∧
  ∃ e γ, w487496 n a b e (gen G) γ

def w022393 (n d a b : ℕ) (G : J → v288669 N A) : Prop := w128340 n d a b G ∧ w678714 (gen G) ∧ w958147 (v609327 (gen G)) ∧
  ∀ f ∈ v609327 (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def w627130 {c : ℕ} (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (j : Fin N) (f : v288669 N A) : v288669 N A :=
  v015178 (Fin.cons f G : Fin (c + 1) → v288669 N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : w915440 N n a A) (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : v288669 N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => w627130 G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => w627130 G κ (μ i) (X (S t j))).det) * γ l' S'

def v113175 (G ξ : J → v288669 N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → v288669 N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', v795985 (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, v795985 (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def w961044 (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def w754622 {L : Type} [Field L] (I : Ideal (v288669 N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def w519771 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (v288669 N A)), I ≤ v609327 I ∧ v609327 (v609327 I) = v609327 I ∧
  (∀ I', I ≤ I' → v609327 I ≤ v609327 I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (w662836 (v609327 I) φ x ↔ w662836 I φ x) ∧ (w662836 I φ x → v466447 (v609327 I) φ x = v466447 I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, w662836 I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, w487496 n a b e (v609327 I) γ ↔ w487496 n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (v609327 I).map (map ψ) ≤ v609327 (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (w662836 (I.map (map ψ)) φ x ↔ w662836 I (φ.comp ψ) x) ∧
      (w662836 I (φ.comp ψ) x → v466447 (I.map (map ψ)) φ x = v466447 I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, w487496 n a b e I γ → w487496 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (w678714 I → w678714 (I.map (map ψ))) ∧ ∀ n d a b, w887255 n d a b I → w887255 n d a b (v609327 (I.map (map ψ))))

def w274341 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → v288669 N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (w662836 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (w662836 (gen G) φ x →
    (∀ w, w ∈ v466447 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), w012146 (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (v015178 G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (v015178 G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ v609327 (gen G), ∀ k, homogeneousComponent k f ∈ v609327 (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → v288669 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (v015178 G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (w910061 ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, v015178 (w910061 ψ G) ι κ = map ψ (v015178 G ι κ)) ∧
    (∀ c, (v589840 c G → v589840 c (w910061 ψ G)) ∧ (w802996 c G → w802996 c (w910061 ψ G))) ∧
    ∀ n d a b, w128340 n d a b G → w128340 n d a b (w910061 ψ G)

def w962625 : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (v288669 N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  v609327 (I.map (map (algebraMap K L))) = (v609327 I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → v288669 N K) (g : ι → v288669 N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → v288669 N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def w582685 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (v288669 N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  v609327 (move g I) = move g (v609327 I) ∧ (∀ (J : Type) (G : J → v288669 N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (w662836 (move g I) φ x ↔ w662836 I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ v466447 (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ v466447 I φ ((g.val.map φ).mulVec x)) ∧
  (w678714 I → w678714 (move g I)) ∧ (v609327 I = I → w958147 I → w958147 (move g I))

def w326511 : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (v288669 N A)) (g : GL (Fin N) A),
  (∀ e γ, w487496 n a b e I γ → ∃ e' γ', w487496 n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, w887255 n d a b I → w887255 n d a b (move g I)

def w994444 : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → v288669 N A)
  (G' : J' → v288669 N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (v589840 c G → v589840 c G') ∧ (w802996 c G → w802996 c G')

def w199437 : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, w627130 G κ j f = ∑ i, pderiv i f * w627130 G κ j (X i)) ∧ (∀ i, w627130 G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → w627130 G κ j (X i) = if i = j then v015178 G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (w627130 G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, w627130 (w910061 ψ G) κ j (map ψ f) = map ψ (w627130 G κ j f)

def w090445 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → v288669 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (v015178 G id κ) ≠ 0 →
  (∀ (f : v288669 N k) (r : ℕ), ∃ q : v288669 N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (v288669 N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def w504069 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → v288669 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (v015178 G id κ) ≠ 0 →
    ∃ P : Ideal (v288669 N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def v717320 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → v288669 N k), w802996 c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, w662836 (gen G) φ x → eval₂ φ x f = 0) → v795985 (gen G) f)

def v129616 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → v288669 N k), v589840 c G →
  (∀ (ι : Fin (c + 1) → J) κ, v795985 (gen G) (v015178 G ι κ)) → w802996 c G

def w820184 : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → v288669 N A) (γ : w915440 N n a A),
  w802996 (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (w487496 n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, w662836 (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def w319901 : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → v288669 N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ w662836 (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : v288669 N A) * (X l : v288669 N A) ^ e ∈ gen G

def w612045 : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → v288669 N A) (d : J → ℕ) (M : κ → ι → v288669 N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → v288669 N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    w961044 A fun L _ φ => ∀ g : ι → v288669 N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (w910061 φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def v810589 : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → v288669 N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    w961044 A fun _ _ φ => ∀ k, w754622 (gen (w910061 φ G)) k = w754622 (gen (w910061 (algebraMap A E) G)) k

def w181039 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → v288669 N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : v288669 N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def w837952 {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (v288669 N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : v288669 N L, f.IsHomogeneous k → v795985 I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → v288669 N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', v795985 I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : v288669 N L, f.IsHomogeneous k ∧ ∀ l, v795985 I (g l - X l ^ e * f)

def w043279 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (v288669 N L)) (l l' : v288669 N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : v288669 N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → w837952 e I

def w799124 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → v288669 N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, w961044 A fun _ _ φ => w837952 e₀ (gen (w910061 φ G))

def w932813 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → v288669 N A), (∀ j, (G j).IsHomogeneous d) →
    w961044 A fun _ _ φ => w128340 n d a b (w910061 φ G) → w128340 n d a b (w910061 (algebraMap A E) G)

def w388257 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → v288669 N A), (∀ j, (G j).IsHomogeneous d) →
    w961044 A fun _ _ φ => w802996 c (w910061 φ G) → w802996 c (w910061 (algebraMap A E) G)

def w554299 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → v288669 N A), (∀ j, (G j).IsHomogeneous d) →
    w961044 A fun _ _ φ => w022393 n d a b (w910061 φ G) → w022393 n d a b (w910061 (algebraMap A E) G)

def w062159 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → v288669 N K), w022393 n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), w022393 n d a b (w910061 φ G)) ∧ ∀ (G' : J → v288669 N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → w022393 n d a b G'

def w291412 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → v288669 N E), w128340 n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → v288669 N A), Function.Injective ι →
    T ⊆ Set.range ι → w910061 ι G = G₀ → w128340 n d a b G

def w128586 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → v288669 N E), w678714 (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → v288669 N A), Function.Injective ι →
    T ⊆ Set.range ι → w910061 ι G = G₀ → w678714 (gen G)

def w638772 : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → v288669 N E)
  (w545084 : Fin p → J → v288669 N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (w545084 i j).IsHomogeneous d) →
  (∀ v : Fin p → E, v113175 G₀ (∑ i, v i • w545084 i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → v288669 N A) (ξ : Fin p → J → v288669 N A),
    Function.Injective ι → T ⊆ Set.range ι → w910061 ι G = G₀ → (∀ i, w910061 ι (ξ i) = w545084 i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), v113175 (w910061 φ G) (∑ i, v i • w910061 φ (ξ i)) → v = 0

def w393837 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (v288669 N K))
  (G : J → v288669 N K), w887255 n d a b I → w958147 I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → w022393 n d a b G ∧ v609327 (gen G) = I

def w289150 : Prop := ∀ (N c : ℕ) (G : Fin c → w704041 N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (v015178 G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def w230632 : Prop := ∀ (N c : ℕ) (G : Fin c → w704041 N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : w704041 N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (v015178 G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : w704041 N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def v806492 : Prop := ∀ (N : ℕ) (P : Ideal (w704041 N)) (u : w704041 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → w909775 {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : w704041 N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def w143681 : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → w704041 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  w802996 c G → w909775 (v439092 G) y → (∀ x ∈ v439092 G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ v439092 G,
    ∃ u f : w704041 N, eval x u ≠ 0 ∧ ∀ z ∈ v439092 G, eval z f = eval z u * y z

def w844654 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → w704041 N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → w802996 c G → (∀ i, w909775 (v439092 G) (Y i)) →
  (∀ x ∈ v439092 G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → v113175 G ξ

end w675311
