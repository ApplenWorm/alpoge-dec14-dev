import P.M25264
import P.M69164

noncomputable section

namespace w439130.w893729.w135607.v193216

open Module w902588 v425721 v234420 v999155

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : w885523 k K g s M}

theorem w844205 {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem w885523.w398914 {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.v778588 (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.v778588 (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.v778588 (∑ i, x i • α i) a' c = ∑ i, x i • D.v778588 (α i) a' c := by
    rw [v778588, w844205, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [v778588, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.v778588 a (∑ i, y i • α' i) c = ∑ i, y i • D.v778588 a (α' i) c := by
    rw [v778588, w844205, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [v778588, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.v778588 a a' (∑ i, z i • γ i) = ∑ i, z i • D.v778588 a a' (γ i) := by
    rw [v778588, w844205, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [v778588, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem w885523.w944933 (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.v778588 (x • a) (y • a') (z • c) = (x * y * z) • D.v778588 a a' c := by
  simpa using D.w398914 (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem w005155 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : v359387 X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 h i)

theorem w818449 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : v359387 X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [w030724 k K] (h : D.w619450 N) (v : AbsoluteValue k ℝ)
include h

namespace w885523.w619450

theorem w822969 (w613781 : v819083) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.w939384.b D.w939384.ξ w j = v c :=
  ((w613781 k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.w253013.mono h1) h.w623496 fun i => i.elim0).2.2 v).1 j

theorem w123263 (w613781 : v819083) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.w939384.b D.w939384.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.w822969 v w613781 h0 h1 j
  exact h3 ▸ v.pos h2

theorem w431925 (re : v703907) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.v778588 a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (w005155 h.p a)).2.1 _ (w005155 h.p a'))).1 17 _ (w005155 h.q c)

theorem w131679 (cl : w325526) (re : v703907) {w r : ℕ} {f : Fin r → K} (hf : v359387 D.X w f) (a : Fin r → k)
    (j : Fin M) : v753664 (D.Q j) (∑ i, a i • f i) (∑ i, a i * w479701 D.Q f i j) ∧
      v753664 (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * w479701 D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ v234420.w623496 D.X D.b N := h.w623496 ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (v359387.v509008 hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨v753664.v078602 cl _ fun i _ => v753664.smul cl ⟨(h1 i).1, rfl⟩ _, v753664.v078602 cl _ fun i _ => v753664.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem w079444 (cl : w325526) (re : v703907) (t : w279396 g M) (j : Fin M) : v753664 (D.Q j) (D.gen t) (D.w939384.row t j) := by
  simp only [w189047.row, Matrix.of_apply, w100870]
  exact (((h.w131679 cl re h.p _ j).1.mul cl (h.w131679 cl re h.p _ j).2).v121055 cl
    ((h.w131679 cl re h.p _ j).1.mul cl (h.w131679 cl re h.p _ j).2)).mul cl (h.w131679 cl re h.q _ j).1

theorem w365118 (w613781 : v819083) (t : w279396 g M) : 0 ≤ D.w939384.w021575 v t := by
  obtain ⟨_, h1, -⟩ := w442971 v D.w939384.B (h.w822969 v w613781 (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := w442971 v D.w939384.B (h.w822969 v w613781 (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := w442971 v D.w939384.C (h.w822969 v w613781 (w := 17) (by omega) (by omega)) t.2.2
  rw [w189047.w021575, h1, h2, h3]
  positivity

theorem w119588 (w613781 : v819083) : 0 ≤ D.w939384.w641148 v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.w123263 v w613781 (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.w365118 v w613781 _)

variable (cl : w325526) (re : v703907) (w613781 : v819083) (w723876 : w775258)
include cl re w613781

theorem w204477 (w573381 : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → w279396 g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.w939384.w021575 v (ι a)) :
    w085440 v (w479701 D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.w939384.b D.w939384.ξ 32) ≤ t ^ dim g 32 * D.w939384.w641148 v := by
  have e : (w479701 D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.w939384.row.submatrix ι id := by
    ext i j
    exact (v753664.v078602 cl _ fun a _ => (h.w079444 cl re (ι a) j).smul cl _).2
  rw [e]
  exact w423565 v w573381 (h.w123263 v w613781 (by omega) le_rfl) _ _ (fun a => D.w939384.w021575 v (ι a)) ht (h.w119588 v w613781) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → w279396 g M => w085440 v (D.w939384.row.submatrix a id)
      (wt v D.w939384.b D.w939384.ξ 32) * ∏ i, D.w939384.w021575 v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include w723876

omit cl re in
theorem v738330 : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → w279396 g M, (∀ t, 0 < D.w939384.w021575 v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.v778588 a a' c = ∑ t, x t • D.gen (ι t) ∧ (w225675 v D.w939384.B (wt v D.w939384.b D.w939384.ξ 7) a ≤ 1 →
      w225675 v D.w939384.B (wt v D.w939384.b D.w939384.ξ 7) a' ≤ 1 → w225675 v D.w939384.C (wt v D.w939384.b D.w939384.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.w939384.w021575 v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := w211147 v D.w939384.B w723876 (h.w123263 v w613781 (w := 7) (by omega) (by omega))
    ((w613781 k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.w253013.mono (by omega)) h.w623496 (v359387.v509008 h.p)).1 h.p.1)
  obtain ⟨σ', w087246, w105579⟩ := w211147 v D.w939384.C w723876 (h.w123263 v w613781 (w := 17) (by omega) (by omega))
    ((w613781 k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.w253013.mono (by omega)) h.w623496 (v359387.v509008 h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (w087246 _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, w838305⟩ := p2 a
  obtain ⟨y, w223984, y2⟩ := p2 a'
  obtain ⟨z, w617143, w020316⟩ := w105579 c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, w223984, w617143, w398914]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (w838305 h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (w020316 h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem w201854 (w573381 : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ v248192 v {ψ | ∃ a a' c,
    w225675 v D.w939384.B (wt v D.w939384.b D.w939384.ξ 7) a ≤ 1 ∧ w225675 v D.w939384.B (wt v D.w939384.b D.w939384.ξ 7) a' ≤ 1 ∧
      w225675 v D.w939384.C (wt v D.w939384.b D.w939384.ξ 17) c ≤ 1 ∧ ψ = D.v778588 a a' c}) :
    w085440 v (w479701 D.Q φ) (wt v D.w939384.b D.w939384.ξ 32) ≤ D.w939384.w641148 v := by
  obtain ⟨ι, h1, h2⟩ := h.v738330 v w613781 w723876
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.w939384.w021575 v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 w570428 w074350 e using fun l => (h3 l).1
    choose x x1 w838305 using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => w813824.v812981 w573381 _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (w838305 l (n1 l) (w570428 l) (w074350 l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.w204477 v cl re w613781 w573381 ι c zero_le_one c1

theorem w047835 (sp : v234420.v602443) (w788783 : w208598) (w573381 : IsNonarchimedean v) : 0 < D.w939384.w641148 v := by
  obtain ⟨ι, h1, h2⟩ := h.v738330 v w613781 w723876
  obtain ⟨e, he⟩ := (v059528 sp D.X h.w236986 h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (w788783 k K D.X (h.w236986 ▸ h.two) (v359387.v509008 he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := w818449 h.p ha
    obtain ⟨a', rfl⟩ := w818449 h.p ha'
    obtain ⟨c, rfl⟩ := w818449 h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.w939384.w021575 v (ι x.2)).bddAbove
  have h3 := h.w204477 v cl re w613781 w573381 ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((w723876 k _ _ (w479701 D.Q e)).2 v _ fun j => (h.w123263 v w613781 (by omega) le_rfl j).le).2.2.2.2
    ((w613781 k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.w253013 h.w623496 (v359387.v509008 he)).1 he.1)
    (h.w123263 v w613781 (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end w885523.w619450

end w439130.w893729.w135607.v193216
