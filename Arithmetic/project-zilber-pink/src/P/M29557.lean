import P.M64728
import P.M49578
import P.M91952

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.U
open Matrix Module Complex w581521.L w581521.Lie

theorem w670872 (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E' E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E' ≤ E) {n : ℕ} (hn : n * finrank ℚ E' ≤ finrank ℚ E)
    {T : Type} [Zero T] (f : Fin n → T) : ∃ t : (ℂ ≃+* ℂ) → T, (∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') ∧
      ∀ (σ : ℂ ≃+* ℂ) k, ∃ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ' a = σ a) ∧ t σ' = f k := by
  classical
  have : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have : NumberField E := ⟨⟩
  have : NumberField E' := ⟨⟩
  have : Nonempty (E' →+* ℂ) := ⟨E'.val.toRingHom⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := n)
    (fun x : E →+* ℂ => x.comp (IntermediateField.inclusion le).toRingHom)
    (by rwa [NumberField.Embeddings.card, NumberField.Embeddings.card, mul_comm])
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le (hy.trans_eq (Fintype.card_coe _).symm))
  choose τ hτ using fun k => H E.toSubfield (finBasis ℚ E).equivFun.injective.countable (x k).1
  obtain ⟨τ₀, h₀⟩ := H E'.toSubfield (finBasis ℚ E').equivFun.injective.countable y
  let R' : (ℂ ≃+* ℂ) → E' → ℂ := fun σ a => σ a
  let s : (E' → ℂ) → Fin n → ℂ ≃+* ℂ := fun u k => ((τ k).trans τ₀.symm).trans (Function.invFun R' u)
  refine ⟨fun σ => Function.extend (fun k (a : E) => s (R' σ) k a) f 0 fun a : E => σ a, fun σ σ' h => ?_, fun σ k => ?_⟩
  · simp only [show R' σ = R' σ' from funext fun a => h a (le a.2), show (fun a : E => σ a) = _ from funext fun a => h a a.2]
  · have e : R' (s (R' σ) k) = R' σ := funext fun a => by
      have : τ k a = τ₀ a := (hτ k ⟨a, le a.2⟩).trans ((RingHom.congr_fun (Finset.mem_filter.1 (x k).2).2 a).trans (h₀ a).symm)
      simp only [R', s, RingEquiv.trans_apply, this, RingEquiv.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := R') ⟨σ, rfl⟩) a
    refine ⟨s (R' σ) k, fun a h => congrFun e ⟨a, h⟩, ?_⟩
    simp only [e]
    refine Function.Injective.extend_apply (fun k k' h => x.injective (Subtype.ext (RingHom.ext fun a => ?_))) _ _ k
    exact (hτ k a).symm.trans ((τ₀.symm.injective (RingEquiv.injective _ (congrFun h a))).trans (hτ k' a))
theorem v890289 {n m : ℕ} {φ : Matrix (Fin n) (Fin m) ℤ} (h : φ.rank = m) :
    Function.Injective (φ.map (Int.cast : ℤ → ℚ)).mulVec := by
  have a := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← Matrix.rank, h, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at a
  have b : LinearIndependent ℤ φ.col := mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 a)
  have c := (linearIndependent_algebraMap_comp_iff (S := ℚ)).2 b
  rw [mulVec_injective_iff]
  exact c

variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {J : w295602 n ℝ} {E E' : w559729} {A : Matrix (Fin r) (Fin r) ℤ} {μ ν ξ : Fin r → ℤ}
theorem w185900 {φ : Matrix (Fin n) (Fin m) ℤ} (h : v200799 L L' φ) : w949582 L' L (φ.map (Int.cast : ℤ → ℚ)) := fun x => by
  have a : ∀ {k : ℕ} (M : w148367 k) (v : w295602 k ℤ), (ad M ℤ v).map (Int.castRingHom ℚ) = ad M ℚ (w684624 v) := fun M v =>
    Matrix.ext fun i j => by
      simp only [ad, w684624, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_id, eq_intCast, Int.cast_sum,
        Int.cast_mul]
  have t : ∀ i, φ.map (Int.cast : ℤ → ℚ) * ad L' ℚ (Pi.single i 1) =
      ad L ℚ (φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → ℚ) := fun i => by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) (h.2 (Pi.single i 1))
    simp only [Matrix.map_mul, a] at this
    rwa [show w684624 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [w684624, Pi.single_apply],
      show w684624 (φ *ᵥ Pi.single i 1) = φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1 from funext fun j => by simp [w684624]] at this
  rw [pi_eq_sum_univ' x]
  simp only [w963047, w758509, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, t]
theorem w131990 (φ : Matrix (Fin n) (Fin m) ℤ) : w041377 φ = w343542 (φ.map (Int.cast : ℤ → ℚ)) := Matrix.ext fun _ _ => by simp [w041377, w343542]

theorem w037500 : w464435 A μ μ := ⟨0, .z, by simp⟩
theorem w480778 (h : w464435 A μ ν) : w464435 A (-μ) (-ν) := by
  obtain ⟨v, h, rfl⟩ := h
  refine ⟨-v, ?_, by rw [mulVec_neg]; abel⟩
  induction h with
  | z => exact neg_zero (G := Fin r → ℤ).symm ▸ .z
  | s v i _ a =>
    convert w038703.s _ i a using 1
    rw [neg_add, ← Pi.single_neg, neg_vecMul]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
theorem w430956 (h : w464435 A μ ν) (h' : w464435 A ν ξ) : w464435 A μ ξ := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨w, h', rfl⟩ := h'
  refine ⟨v + w, ?_, by rw [mulVec_add]; abel⟩
  induction h' with
  | z => rwa [add_zero]
  | s w i _ a =>
    convert w038703.s _ i a using 1
    rw [add_assoc, add_vecMul, vecMul_transpose A v, sub_sub]
theorem box {U} (P : w290982 L J E A U) (a : J ∈ w715738 L) (σ) : P.μ σ ∈ Set.Icc (-1 : Fin r → ℤ) 1 := by
  have : ∀ i, -1 ≤ P.μ σ i ∧ P.μ σ i ≤ 1 := fun i => by
    have e : ad L ℂ (v337716 J) *ᵥ _ = _ := P.w375690 σ i
    have c := congrArg (· *ᵥ (σ ∘ P.e i)) (w178239 a)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, e, mulVec_smul, smul_smul, ← neg_smul] at c
    have h := smul_left_injective ℂ (w369169.v164908 P σ i) c
    generalize P.μ σ i = a at h
    have : ((a * (a - 1) * (a + 1) : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination I * h - (a : ℂ) ^ 3 * (I ^ 2 - 1) * I_sq - a * I_sq
    have := Int.cast_eq_zero.1 this
    simp only [mul_eq_zero] at this
    omega
  exact ⟨fun i => (this i).1, fun i => (this i).2⟩
theorem w252789 (mv : w042696) (P : w290982 L J E A ⊤) (j : J ∈ w715738 L) (cm : w296332 E) (F : P.v359527) {a : ℂ} (ha : a ∈ E)
    (a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0) (t : (ℂ ≃+* ℂ) → Fin r → ℤ) (ht : ∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') :
    ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧ ∀ σ, w464435 A (P.μ σ) (P'.μ σ) ∧
      (0 < (σ a).im → w464435 A (P.μ σ) (t σ) → P'.μ σ = t σ) := by
  classical
  let w := fun σ => if w464435 A (P.μ σ) (t σ) then t σ else P.μ σ
  have w247127 : ∀ σ, w464435 A (P.μ σ) (w σ) := fun σ => by
    simp only [w]; split_ifs with h
    exacts [h, w037500]
  have c := fun σ => w369169.conj P σ (σ.trans starRingAut) fun _ _ => rfl
  have w187560 : ∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = σ' a) → w σ = w σ' := fun σ σ' h => by
    simp only [w, ht σ σ' h, neg_inj.1 ((c σ).symm.trans (w369169.conj P σ' _ fun a b => congrArg star (h a b)))]
  have q : ∀ σ, w464435 A (P.μ σ) (if 0 < (σ a).im then w σ else -w (σ.trans starRingAut)) := fun σ => by
    split_ifs
    · exact w247127 σ
    · have := w480778 (w247127 (σ.trans starRingAut))
      rwa [c, neg_neg] at this
  obtain ⟨J', b, P', f, e⟩ := mv _ L J j E r A P cm F _ q fun σ σ' h => by
    have i : (σ' a).im = -(σ a).im := by rw [h a ha]; rfl
    by_cases s : 0 < (σ a).im
    · rw [if_pos s, if_neg (by linarith), w187560 _ σ fun x y => (congrArg star (h x y)).trans (star_star _)]
    · rw [if_neg s, if_pos (by have := lt_of_le_of_ne (not_lt.1 s) (a0 σ); linarith), neg_neg]
      exact w187560 _ _ h
  exact ⟨J', b, P', f, fun σ => e ▸ ⟨q σ, fun x y => by simp only [w, if_pos x, if_pos y]⟩⟩
theorem w456755 (mv : w042696) (r : ℕ) : ∃ k : ℕ, ∀ {n} {L : w148367 n} {J E E'} {A : Matrix (Fin r) (Fin r) ℤ} (P : w290982 L J E A ⊤),
    J ∈ w715738 L → w296332 E' → w296332 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E → P.v359527 →
    (∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') → ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧
      ∀ σ, w464435 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, f, -, hf⟩ := (Set.finite_Icc (-1 : Fin r → ℤ) 1).fin_param
  refine ⟨k, fun {n L J E E' A} P j w738687 cm le hk F h => ?_⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := w670872 (fun L c => (w810138.F.w094303 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := w738687.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((w738687.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := w252789 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := w252789 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf.ge ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', b, P', F', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [w369169.conj P σ _ fun _ _ => rfl]; exact w480778 w)
    exact ⟨σ'.trans starRingAut, by rw [w369169.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
def w988051 {D : w063846} (P : w290982 D.L D.y₀ E A ⊤) (cm : w296332 E) (t : P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, P.μ σ ≠ 0) : v930451 D E :=
  ⟨1, fun _ => r, fun _ => A, fun _ => ⊤, fun _ => P, cm, ⟨iSup_const, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => t⟩
theorem w665068 (hc : w725101) (ext : w934732) (mv : w042696) (r : ℕ) : ∃ k : ℕ, ∀ {D : w063846} {E E'} {A : Matrix (Fin r) (Fin r) ℤ}
    (P : w290982 D.L D.y₀ E' A ⊤), w296332 E' → w296332 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E →
    ∃ (D' : w063846) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), v200799 D'.L D.L φ ∧ w925012 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      w042895 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ∃ P' : w290982 D'.L D'.y₀ E A ⊤, P'.v359527 ∧
        ∀ σ, w464435 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, hk⟩ := w456755 mv r
  refine ⟨k, fun {D E E' A} P w738687 cm le h => ?_⟩
  obtain ⟨n, L, φ, a, b, c, Q, F, e⟩ := ext _ _ _ D.mem _ _ _ P E w738687 cm le
  obtain ⟨J', x, P', y⟩ := hk Q b w738687 cm le h F fun σ σ' h => e ▸ neg_inj.1
    ((w369169.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (w369169.conj P σ' _ fun a b => congrArg star (h a b)))
  rw [e] at y
  refine ⟨⟨n, L, J', connectedComponentIn_subset _ _ x⟩, φ, a, w894284 hc (w185900 a) (v890289 a.1)
    (mem_connectedComponentIn D.mem) (w131990 φ ▸ b) (w131990 φ ▸ x), ⟨w231498 (w185900 a), c.trans (Submodule.span_mono ?_)⟩, P', y⟩
  rintro _ ⟨ω, v, s, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem up (hc : w725101) (ext : w934732) (mv : w042696) : w335341 := by
  rintro D E' ⟨p⟩
  have i : ∀ j, w415322 D (p.U j) := fun j x y b => by
    refine Submodule.iSup_induction p.U (motive := fun x => ad D.L ℚ x *ᵥ y ∈ p.U j) (p.sum.1.ge trivial) (fun l x a => ?_)
      (by simp [w611040]) fun x x' a a' => by simpa only [w512220, add_mulVec] using add_mem a a'
    by_cases e : j = l
    · subst e; exact w369169.v121055 (p.P j) x a y b
    · exact (w860166.1 (p.sum.2 j l e b) x a).symm ▸ zero_mem _
  choose W i' c using fun j => (i j).w619158
  choose F ι π s e _ f _ g using fun j => (i j).w996675 (i' j) (c j)
  choose Q q _ using fun j => v653279 (J' := (F j).y₀) (U' := ⊤) (p.P j) (s j).w314679 (by rw [← e]; exact w656706 (s j).w314679 _)
    (fun l z => ((p.P j).mem l).1 (by
      rw [← w369169.v062926 (p.P j) (β := ι j * π j) (fun x a => by rw [← mulVec_mulVec, f j x a]) l, w675402, ← mulVec_mulVec, z,
        mulVec_zero])) (eq_top_iff.2 fun x _ => ⟨_, g j x, (s j).v361912 x⟩)
  choose k hk using w665068 hc ext mv
  refine ⟨∑ j, k (p.r j), fun E cm le h => w718892 cm (fun j => (s j).hom (e j)) (fun j x => ⟨_, (s j).v361912 x⟩) (fun x a y _ => ?_)
    fun j => ?_⟩
  · have : ⨆ j, p.U j ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := iSup_le fun j u b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← f j u b, mulVec_mulVec, (s j).w465623, a, w611040, Matrix.mul_zero, zero_mulVec]
    rw [w605519, w691207, show ad D.L ℚ x = 0 from ext_of_mulVec_single fun l =>
      (LinearMap.mem_ker.1 (this (p.sum.1.ge trivial))).trans (zero_mulVec _).symm, show w343542 0 = 0 from w757076, zero_mulVec, neg_zero]
  · obtain ⟨D', φ, -, a, b, P', x, y⟩ := hk _ (Q j) p.cm cm le (le_trans (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := fun j => k (p.r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) h)
    obtain ⟨-, t1, t2, σ, w823203⟩ := p.w698839 j
    obtain ⟨σ', w748634⟩ := (y σ).2 _ w037500
    exact ⟨D', _, a, b, w988051 P' cm ⟨x, t1, t2, σ', by rwa [w748634, q]⟩, fun _ σ ν w => (y σ).2 ν (w430956 (y σ).1 w)⟩

theorem w062166 {s : ℕ} {B : Matrix (Fin s) (Fin s) ℤ} (h : Is A B) (b : B.IsSymm) : Aᵀ = A ∧ r = s := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨by simpa [IsSymm] using b.submatrix e, Fin.equiv_iff_eq.1 ⟨e⟩⟩
theorem w654221 : w410345 := fun hc _ w524655 ext w939384 dec w592866 w641148 _ up D => by
  obtain ⟨m, F, π, a, b⟩ := dec D
  have one : ∀ j, ∃ G α z E, w925012 (F j) G α z ∧ Nonempty (v930451 G E) := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := w524655 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    obtain ⟨n, L, φ, e1, e2, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
    have w847787 : J ≠ 0 := fun z => (a j).2.1 (w084852 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := w653426 P x' w847787
    let G : w063846 := ⟨n, L, _, e2⟩
    have l : w925012 (F j) G _ 0 := w894284 hc (w185900 e1) (v890289 e1.1) x (w131990 φ ▸ e2) (w131990 φ ▸ mem_connectedComponentIn e2)
    have t : Aᵀ = A ∧ 2 ≤ r → ∃ G α z E, w925012 (F j) G α z ∧ Nonempty (v930451 G E) := fun t =>
      ⟨G, _, _, E, l, ⟨w988051 (D := G) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩⟩
    rcases w939384 r A (Set.range P.μ) P.w133764.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, s⟩ with h | h | h | h
    · obtain ⟨G', α, z, u, v⟩ := w592866 G E r A Q cm f (fun z => s (funext fun i => by
        have := Q.w375690 σ i
        rw [show v337716 (w041377 φ *ᵥ J) = 0 from funext fun k => ofReal_eq_zero.2 (congrFun z k), w059037, w611040, zero_mulVec, e] at this
        simpa using (smul_eq_zero.1 this.symm).resolve_right (w369169.v164908 Q σ i))) (e ▸ h)
      exact ⟨G', _, _, E, w882122 l u, v⟩
    · exact t ((w062166 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
    · exact t ((w062166 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega)
    · exact t ⟨(w062166 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  choose G α z E' l p using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := w611927 G
  obtain ⟨γ, -, g⟩ := d.v569708 (fun j => (a j).2.2.1) b l
  classical
  obtain ⟨r, E, r1, r2, cm, sp, e⟩ := w641148 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, q, w⟩ := w718892 cm (fun j => (d.w942729 j).hom (d.w253539 j)) (fun j x => ⟨_, (d.w942729 j).v361912 x⟩) (fun x h y _ => by
    rw [w668922 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show w729349 (0 : w295602 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  refine ⟨D', _, _, _, w882122 g x, ⟨y, E, q, w, r, r1, r2, fun ν n1 w570428 f f1 f2 => sp ν n1 w570428 f f1 (f2.trans
    (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ))))⟩, fun u _ => ?_⟩
  rw [add_zero, w932100, ← mulVec_mulVec, ← mulVec_add, LinearMap.range_eq_map, w211200]
  exact ⟨_, w889875, rfl⟩
end w581521.Top.U
