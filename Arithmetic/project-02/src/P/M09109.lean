import P.M31453

namespace w439130.v240138.w501209
open w563048.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem w681794 (p : Prop) : v539298 fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem w542906 (a : K) : v539298 fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem w515912 (h : v539298 P) (e : ∀ R, P' R ↔ P R) : v539298 P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem w484078 (h : v539298 P) (h' : v539298 P') : v539298 fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem w676166 {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, v539298 (P i)) : v539298 fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem w086317 {p : Prop} (h : p → v539298 P) : v539298 fun R => p → P R := by
  by_cases e : p
  · exact w515912 (h e) (by simp [e])
  · exact w515912 (w681794 True) (by simp [e])

theorem w135977 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, v539298 (P i)) :
    v539298 fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact w515912 (w681794 True) (by simp)
  | insert i T _ ih => exact w515912 (w484078 (h i) ih) (by simp)

theorem w803908 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, v539298 (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : v539298 fun R => ∀ i, P i R :=
  w515912 (w135977 T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem w473480 {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, v539298 (P i)) :
    v539298 fun R => ∀ i, P i R := w803908 Finset.univ h (by simp)

theorem w466859 (s : Set L) (y : L) : v539298 fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => w394308 (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => w551681 hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem w466619 (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem w079481 (φ y : L) : v539298 fun R : Subring K => y ∈ w163803 R φ :=
  w515912 (w676166 fun p : L[X] => w484078 (w681794 _) (w803908 p.support (fun i => w466859 {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => w832222.trans (w466619 _ _)

theorem w951582 (s : Set L) (y : L) : v539298 fun R : Subring K => w883243 (gen R s) y :=
  w484078 (w681794 _) (w484078 (w466859 _ _) (w466859 _ _))

theorem w338425 (y : K) : v539298 fun R : Subring K => w883243 R y :=
  w484078 (w681794 _) (w484078 (w542906 _) (w542906 _))

theorem w052614 (p : K[X][Y]) : v539298 fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  w803908 p.support (fun i => w803908 (p.coeff i).support (fun _ => w542906 _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem w377791 {n : ℕ} (e : Fin n → L) (y : L) : v539298 fun R : Subring K => w130144 R e y :=
  w676166 fun _ => w484078 (w473480 fun _ => w542906 _) (w681794 _)

theorem w599363 (h : v539298 P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : v539298 P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → v921748 K L)

theorem w959440 (c : w289150 K L m) : v539298 fun R : Subring K => c.w767388 R Q := by
  have h1 : v539298 fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    w515912 (w484078 (w052614 c.G) (w052614 c.h)) (by simp [forall_and])
  have h2 : v539298 fun R : Subring K =>
      ∃ p ∈ ({v608009 c.G, derivative c.G, w494919 c.G} : Set K[X][Y]), w883243 (c.ring R) (c.val p) :=
    w676166 fun _ => w484078 (w681794 _) (w951582 _ _)
  have h3 : v539298 fun R : Subring K => ∀ j, c.w538610 = some j → w883243 (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.v294300 Q ∈ c.ring R :=
    w473480 fun j => w086317 fun _ => w484078 (w951582 _ _) (w484078 (w803908 {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => w086317 fun _ => w484078 (w681794 _) (w542906 _)) fun y hy _ h => absurd (by simpa using h) hy)
      (w466859 _ _))
  exact w599363 (w484078 h1 (w484078 h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem w104073 (d : Derivation K L L) (k : ℕ) (Δ : w194980 K L m) :
    v539298 fun R : Subring K => Δ.w767388 R Q d k := by
  have h1 : v539298 fun R : Subring K => ∀ b, w130144 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    w473480 fun _ => w484078 (w377791 _ _) (w466859 _ _)
  have h2 : v539298 fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ w163803 R (Δ.φ b) :=
    w473480 fun _ => w473480 fun _ => w079481 _ _
  have h3 : v539298 fun R : Subring K => ∀ b, ∀ c ∈ Δ.w961102 b, c.φ = Δ.φ b ∧ c.w767388 R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ w883243 (c.ring R) (Δ.u b / c.v222264 Q d ^ k) :=
    w473480 fun _ => w135977 _ fun c => w484078 (w681794 _) (w484078 (w959440 Q c) (w484078 (w466859 _ _)
      (w484078 (w473480 fun _ => w466859 _ _) (w951582 _ _))))
  have h4 : v539298 fun R : Subring K => ∀ b, ∃ β : w289150 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.w961102 b, β c * c.val c.h = 1 := by
    refine w473480 fun b => w515912 (w676166 fun β : w289150 K L m → L => w484078 (w135977 (Δ.w961102 b)
      fun c => w466859 (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (w681794 (∑ c ∈ Δ.w961102 b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.w961102 b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine w599363 (w484078 h1 (w484078 h2 (w484078 h3 (w484078 h4 (w484078 ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.w667821, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact w473480 fun _ => w676166 fun _ => w676166 fun _ => w676166 fun _ =>
      w484078 (w473480 fun _ => w466859 _ _) (w484078 (w681794 _) (w338425 _))
  · exact w676166 fun _ => w676166 fun _ => w676166 fun _ =>
      w484078 (w473480 fun _ => w466859 _ _) (w484078 (w681794 _) (w338425 _))

end w439130.v240138.w501209
