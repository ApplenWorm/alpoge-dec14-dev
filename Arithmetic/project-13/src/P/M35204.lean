import P.M72512

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w967429 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem w588342 {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (w317477 p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : ι => m + 1) := by
  simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem w194685 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : w300491 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem w316599 {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (v129527 S fun _ : κ => m + 1) →ₐ[K] v129527 S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : w300491 p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : w300491 p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : w007973 K (m + 1) ι) :
    F (w578634 p m x ν Q) = w578634 p m x' ν' Q := by
  unfold w578634
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  simp only [w300491.map, map_add, map_sum, map_mul]
  congr 1
  · exact w967429 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact w967429 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact w967429 fun j hj => by
        rw [WittVector.map_coeff, w588342 _ hj, w588342 _ hj]; exact hX _

private theorem w353929 {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (v129527 S fun _ : ι => m + 1) →ₐ[K] v129527 S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : w300491 p ι S} {x' : w300491 p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : w007973 K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  simp only [w300491.map, Pi.add_apply, map_add]
  congr 1
  · exact w967429 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact w967429 fun j hj => by
      rw [WittVector.map_coeff, w588342 _ hj, w588342 _ hj]; exact hX _

private theorem w307439 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : w300491 p ι S)
    (Q : w007973 K (m + 1) ι) (I : v174850 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := w353929 (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := w317477 p _ K) (x' := x) (fun l j hj => by rw [w588342 _ hj]; exact w695311 (K := K) x _) Q
  rw [← h, w258541, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem w657401 {ι : Type} [Fintype ι] [DecidableEq ι] (a : v174850 fun _ : ι => m + 1) :
    ∑ l, w731930 p a l = Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem w445574 {ι : Type} (a : v174850 fun _ : ι => m + 1) :
    v957260 p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section w636955
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def w251486 (v : v973332 fun _ : ι × κ => m + 1) : v973332 fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def w210711 (b : v174850 fun _ : ι × κ => m + 1) : v174850 fun _ : ι => m + 1 :=
  Finsupp.mapDomain w251486 (b.filter fun v => v.1.1.2 = k)

private def w333550 (b : v174850 fun _ : ι × κ => m + 1) : v174850 fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem w380257 (w : ℕ → ℕ) (b : v174850 fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => w v.1.2) (w210711 k b) +
      Finsupp.weight (fun v : v973332 fun _ : ι × κ => m + 1 => w v.1.2) (w333550 k b) =
    Finsupp.weight (fun v : v973332 fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => w v.1.2) (w210711 k b) =
      Finsupp.weight (fun v : v973332 fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [w210711, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, w333550, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem w050692 (v : v973332 fun _ : ι × κ => m + 1) (n : ℕ) :
    w210711 k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (w251486 v) n else 0 := by
  split_ifs with h
  · rw [w210711, Finsupp.filter_single_of_pos
      (p := fun v : v973332 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [w210711, Finsupp.filter_single_of_neg
      (p := fun v : v973332 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem w481337 (v : v973332 fun _ : ι × κ => m + 1) (n : ℕ) :
    w333550 k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : v973332 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : v973332 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem w269332 (b b' : v174850 fun _ : ι × κ => m + 1) :
    w210711 k (b + b') = w210711 k b + w210711 k b' := by
  rw [w210711, w210711, w210711, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem w669816 (b b' : v174850 fun _ : ι × κ => m + 1) :
    w333550 k (b + b') = w333550 k b + w333550 k b' :=
  Finsupp.filter_add

private theorem w886437 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : w300491 p (ι × κ) (v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : v973332 fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (w251486 v) else C (X v))
    (b : v174850 fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (w210711 k b) (monomial (w333550 k b) (algebraMap K S c)) := by
  have w728137 : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (w210711 k b) (monomial (w333550 k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, w210711, w333550, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b w573381 hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, w269332, w669816,
        w050692, w481337]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [w728137, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end w636955

section w712526
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem w305797 {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ w388550 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem w347038 (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (w713276 : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply w713276
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem w532666 {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ w388550 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [w305797]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end w712526

section w597018
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w764841 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : w007973 K (m + 1) ι} (hQ : Q ∈ w271546 p _ K 1 d) (x : w300491 p ι S)
    {I : v174850 fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [w307439] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, w895881⟩ := w166669 (mem_support_iff.2 ha)
  have w795580 := w606670.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [w445574, div_le_iff₀ hp] at w795580
  have h1 : Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← w657401, ← w657401, w895881]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast w795580
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem w175622 {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (w673783 p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : ι => m + 1) := by
  simp only [w673783, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact w588342 l hj

private theorem w663997 (Q : w007973 K (m + 1) ι) (x : w300491 p ι S) (I : v174850 fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (w578634 p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((w578634 p m (w300491.map C (w300491.map C x)) (w673783 p m 0 k (w664170 p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (v129527 S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then w317477 p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((w300491.map (C : (v129527 S fun _ : ι × κ => m + 1) →+*
          v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (w300491.map (C : S →+* v129527 S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [w300491.map, WittVector.map_coeff, mapAlgHom_apply, hφ, w194685]
  have w563615 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((w673783 p m 0 k (w664170 p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = w317477 p _ S l := by simp [hν₁]
      rw [w175622 _ _ l hj, e, w588342 _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [w673783, w664170, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        w588342 _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact w695311 (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := w316599 (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 w563615 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((w300491.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [w300491.map, WittVector.map_coeff, hψ, w194685]
  have w678936 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, w588342 _ hj, AlgHom.coe_restrictScalars', hψ]
      exact w695311 (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, w194685]
  have h2 := w316599 (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 w678936 Q
  have e1 : ((w578634 p m (w300491.map C (w300491.map C x)) (w673783 p m 0 k (w664170 p m S ι κ))
      Q).coeff I).map φ.toRingHom = (w578634 p m (w300491.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((w578634 p m (w300491.map C x) ν₁ Q).coeff I) = (w578634 p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end w597018

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem w690047 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : v174850 fun _ : ι × κ => m + 1} {I' : v174850 fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, w731930 p b (i, k) = w731930 p I' i) :
    Finsupp.weight (fun v : v973332 fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← w657401, ← w657401, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem w283253 : w150575 := by
  intro w274997 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ w285542 hI
  classical
  set x' : w300491 p ι (v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    w300491.map C (w300491.map C x) with hx'
  refine ⟨(w578634 p m x' (w673783 p m 0 k (w664170 p m S ι κ)) Q).coeff I,
    fun ν => w663997 Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (v129527 S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        w317477 p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', w300491.map, WittVector.map_coeff, hf, w194685]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((w673783 p m 0 k (w664170 p m S ι κ) l k').coeff j) =
          (w673783 p m b k (w664170 p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [w175622 _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [w673783]
      · simp [w673783, h, WittVector.map_coeff, hf, w194685]
    have h := w316599 (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, w507736⟩ := w274997 p m Γ K ι κ hΓ
  have hsum : (w578634 p m x' (w673783 p m 0 k (w664170 p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (w210711 k b) (monomial (w333550 k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have w800729 : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := w353929 (mapAlgHom (IsScalarTower.toAlgHom K S
          (v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', w300491.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : v973332 fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => w673783 p m 0 k (w664170 p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (w251486 v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, w175622 _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [w673783, h, ↓reduceIte, w664170, WittVector.map_coeff, w588342 _ v.2]
        rfl
    rw [(w507736 _ (w673783 p m 0 k (w664170 p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [w800729 I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [w886437 k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β w713276 => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := w532666 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (w285542 I' (not_le.1 hlt))
    obtain ⟨w908846, -, w698157⟩ := hM I' I b hb
    have h1 := w380257 k (fun j => j * p ^ j) b
    have h2 := w380257 k (fun j => p ^ j) b
    have h3 := w690047 w908846
    have h4 := w764841 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at w713276
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := w347038 _ _ _ _ _ w713276
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨w908846, -, -⟩ := hM I' I b hb
    have h2 := w380257 k (fun j => p ^ j) b
    have h3 := w690047 w908846
    have h4 := w764841 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [w445574, w445574, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end w439130.w078010
