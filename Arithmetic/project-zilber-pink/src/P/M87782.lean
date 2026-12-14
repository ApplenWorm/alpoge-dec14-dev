import P.M87357

set_option autoImplicit false
noncomputable section
namespace w581521.LT.R
open Matrix LieAlgebra LieModule Module
attribute [-simp] zsmul_eq_mul
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔲 : LieSubalgebra ℂ 𝔤} {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype σ] [Fintype τ] {R : w816339 H ι κ} {g d : ℤ} {μ μ' : ι → ℤ}
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y

def w744049 (b : LieAlgebra.Basis σ H) (e : τ ≃ σ) : LieAlgebra.Basis τ H :=
  ⟨b.A.submatrix e e, b.h ∘ e, b.e ∘ e, b.f ∘ e, by simpa [e.surjective.range_comp] using b.cartan_eq_lieSpan,
    by simpa [e.surjective.range_comp] using b.span_ef, b.linInd.comp _ e.injective, by
      classical exact nondegenerate_iff_det_ne_zero.2 (by simpa using b.nondegen.det_ne_zero),
    fun _ => b.sl2 _, fun _ _ => b.lie_h_h _ _, fun _ _ => b.lie_h_e _ _, fun _ _ => b.lie_h_f _ _,
    fun _ _ d => b.lie_e_f_ne _ _ (e.injective.ne d)⟩
def w614498 (x : 𝔤) : LieSubalgebra ℂ 𝔤 := ⟨v817048 x, fun {p q} a b => by
  induction a using Submodule.iSup_induction' with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [add_lie]; exact Submodule.add_mem _ u v
  | mem i p a => exact (iSup_le fun j q b => Submodule.mem_comap.2 <| Submodule.mem_iSup_of_mem (i + j) (by
      simp only [End.mem_eigenspace_iff, ad_apply] at a b ⊢
      rw [leibniz_lie, a, b, smul_lie, lie_smul, Int.cast_add, add_smul]) : v817048 x ≤ (v817048 x).comap (ad ℂ 𝔤 p)) b⟩
theorem w358304 (E : w213904 R.ω g d) {x y : 𝔤} (a : x ∈ H) (b : y ∈ H) (p : ad ℂ 𝔤 x ^ 3 = ad ℂ 𝔤 x) (q : ad ℂ 𝔤 y ^ 3 = ad ℂ 𝔤 y)
    (h : κ⟮x, y⟯ = 0) : x = 0 ∨ y = 0 := by
  have k : ∀ x ∈ H, ad ℂ 𝔤 x ^ 3 = ad ℂ 𝔤 x → ∃ μ, R.w337609 μ = x ∧ w988684 R.ω μ := fun x a p => by
    have : ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n ∧ -1 ≤ n ∧ n ≤ 1 := fun k => by
      have := congrArg (R.B.repr · k) (LinearMap.congr_fun p (R.B k))
      simp only [pow_succ, pow_zero, one_mul, End.mul_apply, ad_apply, R.co a, R.B.repr_self, Finsupp.single_eq_same, mul_one] at this
      rcases mul_right_eq_self₀.1 this with q | q
      exacts [(mul_self_eq_one_iff.1 q).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩), ⟨0, by simp [q]⟩]
    exact (R.int a fun k => (this k).imp fun _ a => a.1).imp fun μ e => ⟨e, fun k => let ⟨n, u, v⟩ := this k
      (by rw [← e, R.w751247] at u; exact_mod_cast u : R.ω k ⬝ᵥ μ = n) ▸ v⟩
  obtain ⟨μ, rfl, m⟩ := k x a p
  obtain ⟨μ', rfl, m'⟩ := k y b q
  by_contra! c
  have := E.w225675 m fun z => c.1 (by rw [z, map_zero])
  have := E.w225675 m' fun z => c.2 (by rw [z, map_zero])
  have r : Q R.ω (μ + μ') (μ + μ') = 4 * d := by
    rw [R.w433707, Int.cast_eq_zero] at h
    simp only [map_add, LinearMap.add_apply, w993658 μ' μ]
    omega
  have := E.num
  obtain z | ⟨k, z⟩ := E.v078602 m m' r.le
  · have := E.w225675 z fun z => by rw [z, map_zero] at r; omega
    omega
  omega
variable [FiniteDimensional ℂ 𝔤] (nd : w982008 𝔲) (sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H)
include nd sc
include R in
theorem v072991 [IsSimple ℂ 𝔲] : ∃ n, Nonempty (LieAlgebra.Basis (Fin n) (H.comap 𝔲.incl)) := by
  classical
  have : IsLieAbelian (H.comap 𝔲.incl) := ⟨fun x y => Subtype.ext (Subtype.ext (R.w085426 _ x.2 _ y.2))⟩
  have : (H.comap 𝔲.incl).IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => sc _ y.2 fun x k => R.w556644 nd sc _
    ⟨𝔲.lie_mem k.1 y.2, (LieSubalgebra.mem_normalizer_iff' _ y).1 m ⟨x, k.1⟩ k.2⟩ fun t a => by
      rw [w091031, R.w085426 x k.2 t a.2, map_zero, neg_zero]) (LieSubalgebra.le_normalizer _)⟩
  have : IsAddTorsionFree 𝔲 := .of_isTorsionFree ℂ 𝔲
  exact ⟨_, ⟨w744049 (exists_basis_of_base (IsKilling.rootSystem _).nonempty_base.some).choose (Fintype.equivFin _).symm⟩⟩
variable (E : w213904 R.ω g d) (nm : H ≤ 𝔲.normalizer) (b : LieAlgebra.Basis σ (H.comap 𝔲.incl))
include E nm
theorem w996675 : ∃ (k : σ → κ) (y : σ → ι → ℤ), ∀ i, R.w279396 𝔲 (R.ω (k i)) (y i) (b.e i) (b.f i) ∧ R.w337609 (y i) = b.h i ∧
    (∀ x, Q R.ω (y i) x = g * R.ω (k i) ⬝ᵥ x) ∧ ∀ j, R.ω (k i) ⬝ᵥ y j = b.A i j := by
  have s : ∀ i, IsSl2Triple (b.h i).1 (b.e i).1 (b.f i).1 := fun i => ⟨fun z => (b.sl2 i).1 (Subtype.ext z),
    congrArg Subtype.val (b.sl2 i).2, congrArg Subtype.val (b.sl2 i).3, congrArg Subtype.val (b.sl2 i).4⟩
  choose y q using fun i => R.int (x := b.h i) (b.h' i).2 fun k => (v383748 (s i) (fun _ => Set.univ) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) trivial (R.B.ne_zero k) (R.wt k _ (b.h' i).2)).imp fun _ a => a.1
  choose k p using fun i => not_forall.1 (mt R.B.forall_coord_eq_zero_iff.1 (s i).e_ne_zero)
  have w : ∀ i, ∀ x ∈ H, ∀ c : ℂ, ⁅x, (b.e i).1⁆ = c • (b.e i).1 → R.w (R.ω (k i)) x = c := fun i x m c a =>
    mul_right_cancel₀ (p i) ((R.co m _ _).symm.trans (by simp [a]))
  have e : ∀ i x (m : x ∈ 𝔲 ⊓ H), ⁅x, (b.e i).1⁆ = b.baseSupp i ⟨⟨x, m.1⟩, m.2⟩ • (b.e i).1 := fun i x m =>
    congrArg Subtype.val (b.baseSupp_apply_smul_e i ⟨⟨x, m.1⟩, m.2⟩).symm
  have t : ∀ i, R.w279396 𝔲 (R.ω (k i)) (y i) (b.e i) (b.f i) := fun i => ⟨q i ▸ s i, (b.e i).2, (b.f i).2,
    fun x m => (w i x m.2 _ (e i x m)).symm ▸ e i x m, fun x m => by
      rw [map_neg, LinearMap.neg_apply, w i x m.2 _ (e i x m), neg_smul, eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
      exact congrArg Subtype.val (b.baseSupp_apply_smul_f i ⟨⟨x, m.1⟩, m.2⟩)⟩
  refine ⟨k, y, fun i => ⟨t i, q i, fun x => ?_, fun j => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := E.w255345 (k i) fun z => by simpa [z] using (t i).v224196
    obtain rfl : y i = c := w015127.v482476 (T := ⊤) R.w453116 ⟨trivial, (t i).v224196, fun x _ => by
      obtain ⟨c, a⟩ := (t i).v532100 nd sc ((𝔲.mem_normalizer_iff _).1 (nm (R.w486617 x)) _ (b.e i).2)
        (zero_add (R.ω (k i)) ▸ (t i).w574703.v056009 fun z m => by simpa using R.w085426 z m.2 _ (R.w486617 x))
      have := w488808 (R.w337609 x) (b.e i) (b.f i)
      rw [a, (t i).t.lie_e_f, R.w433707, ← w i _ (R.w486617 x) c a, R.w751247, map_smul, LinearMap.smul_apply, smul_eq_mul, w993658] at this
      exact_mod_cast (by rw [← this, ← (t i).w475049]; ring : (2 * Q R.ω (y i) x : ℂ) = Q R.ω (y i) (y i) * (R.ω (k i) ⬝ᵥ x : ℤ))⟩ c1
    have := c1.2.2 x trivial
    rw [c2] at this
    linarith
  exact_mod_cast (R.w751247 _ _).symm.trans (w i _ (R.w486617 _) (b.A i j) (by
    rw [q, Int.cast_smul_eq_zsmul]; exact congrArg Subtype.val (b.lie_h_e i j)))
theorem sym : b.Aᵀ = b.A ∧ Fintype.card σ ≤ Fintype.card ι := by
  obtain ⟨k, y, t⟩ := w996675 nd sc E nm b
  refine ⟨Matrix.ext fun i j => mul_left_cancel₀ (show g ≠ 0 by have := E.num; omega) ?_, ?_⟩
  · rw [transpose_apply, ← (t i).2.2.2, ← (t j).2.2.2, ← (t i).2.2.1, ← (t j).2.2.1, w993658]
  simpa using (LinearIndependent.of_comp (v := fun i j => (y i j : ℂ)) R.el (by
    convert b.linInd.map' 𝔲.toSubmodule.subtype (Submodule.ker_subtype _) using 1
    exact funext fun i => (t i).2.1)).fintype_card_le_finrank
omit nd sc E nm [FiniteDimensional ℂ 𝔤] in
theorem w902116 {K : LieSubalgebra ℂ 𝔤} (h : ∀ i, (b.e i).1 ∈ K ∧ (b.f i).1 ∈ K) : 𝔲 ≤ K := fun x m =>
  (LieSubalgebra.lieSpan_le (K := K.comap 𝔲.incl)).2 (Set.union_subset (Set.range_subset_iff.2 fun i => (h i).1)
    (Set.range_subset_iff.2 fun i => (h i).2)) (b.span_ef.ge (trivial : (⟨x, m⟩ : 𝔲) ∈ ⊤))
variable [IsKilling ℂ 𝔤]
theorem w481399 {x : 𝔤} (p : R.w654877 𝔲 0 x) (q : ∀ i, κ⟮x, (b.h i).1⟯ = 0) (z : 𝔤) (m : z ∈ 𝔲) : ⁅z, x⁆ = 0 := by
  obtain ⟨k, y, t⟩ := w996675 nd sc E nm b
  rw [← lie_skew, w902116 b (K := w684624 {x}) (fun i => ?_) m x rfl, neg_zero]
  obtain ⟨t, u, v, -⟩ := t i
  obtain ⟨k', r⟩ := E.neg (k i)
  have : Q R.ω (y i) (y i) = 2 * g := by rw [v, t.v224196, mul_comm]
  exact ⟨fun _ a => a ▸ w816339.v746323 E t.v779951.1 t.v224196 this p (u ▸ q i) t.w574703, fun _ a => a ▸ w816339.v746323 E t.symm.v779951.1 (r ▸ t.symm.v224196)
    (by simpa using this) p (by simp [u, q]) (r ▸ t.wf)⟩
include b in
theorem w843997 (l : Fintype.card σ + 1 < Fintype.card ι) (N W : Submodule ℂ 𝔤) (a : ∀ z : 𝔤, (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a ∈ N, ⁅z, a⁆ ∈ N)
    (c : ∀ a ∈ N, ∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ⁅z, a⁆ = 0 → a ∈ W) : N ≤ W :=
  R.v989340 (𝔥 := w684624 (𝔲 : Set 𝔤)) (fun z m => a z m.1) fun k z m _ w => by
  obtain ⟨u, p, q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi (fun i : Option σ =>
    i.elim (R.w (R.ω k)) fun i => killingForm ℂ 𝔤 (b.h i)) ∘ₗ R.el) (by simpa using l))
  have h := (R.w370625 _).2 ⟨u, rfl⟩
  have o := w481399 nd sc E nm b (fun x m => by simpa using R.w085426 x m.2 _ h) fun i => (w484959 _ _).trans (congrFun p (some i))
  exact c z m _ h (fun o => q (funext fun i => by simpa [o, Pi.single_apply] using (R.w751425 (Pi.single i 1) u).symm)) o
    (by rw [w _ ⟨o, h⟩, show R.w _ _ = 0 from congrFun p none, zero_smul])
set_option maxHeartbeats 400000 in
omit b in
theorem w616045 {n : ℕ} (b : LieAlgebra.Basis (Fin (n + 1)) (H.comap 𝔲.incl)) (w420966 : w457959 b.A g d) (m : μ ∈ R.T 𝔲 ∧ w988684 R.ω μ ∧ μ ≠ 0) :
    ∃ ν ∈ H, v817048 ν = ⊤ ∧ v817048 ((2 : ℂ)⁻¹ • ν) = 𝔲.toSubmodule ⊔ (maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule := by
  obtain ⟨k, y, t⟩ := w996675 nd sc E nm b
  obtain ⟨δ, Y, d0, d1, d2⟩ := w420966
  have sp : ∀ φ : 𝔤 →ₗ[ℂ] ℂ, (∀ i, φ (R.w337609 (y i)) = 0) → ∀ x ∈ 𝔲 ⊓ H, φ x = 0 := fun φ a x m =>
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (congrArg φ (t i).2.1).symm.trans (a i)) :
      _ ≤ LinearMap.ker (φ ∘ₗ 𝔲.toSubmodule.subtype)) (b.coe_cartan_eq_span.le (show (⟨x, m.1⟩ : 𝔲) ∈ _ from m.2))
  have c1 : ∀ u (v : Fin (n + 1) → ℤ), u ⬝ᵥ ∑ i, v i • y i = v ⬝ᵥ fun i => u ⬝ᵥ y i := fun u v => by
    simp only [dotProduct_sum, dotProduct_smul]; rfl
  have c2 : ∀ i v, R.ω (k i) ⬝ᵥ ∑ i, v i • y i = (b.A *ᵥ v) i := fun i v => by simp only [c1, (t i).2.2.2]; exact dotProduct_comm _ _
  have w915672 : ∀ v : Fin (n + 1) → ℤ, ∑ i, v i • y i ∈ R.T 𝔲 := fun v => sum_mem fun i _ => zsmul_mem (t i).1.v779951.1 _
  have w905775 : ∀ (v : Fin (n + 1) → ℤ) x, Q R.ω (∑ i, v i • y i) x = g * (∑ i, v i • R.ω (k i)) ⬝ᵥ x := fun v x => by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, fun i => (t i).2.2.1 x, sum_dotProduct, smul_dotProduct,
      smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have w383179 : ∀ i v, R.ω (k i) ⬝ᵥ ∑ j, (Y *ᵥ v) j • y j = δ * v i := fun i v => by rw [c2, mulVec_mulVec, d1, smul_mulVec, one_mulVec]; rfl
  have G : 0 < g := by have := E.num; omega
  have mu : δ • μ = ∑ j, (Y *ᵥ fun i => R.ω (k i) ⬝ᵥ μ) j • y j := sub_eq_zero.1 (w196408 R.w453116 (Int.cast_eq_zero.1 ((R.w433707 _ _).symm.trans
    (sp _ (fun i => by rw [R.w433707, w993658, (t i).2.2.1, dotProduct_sub, w383179]; simp) _ ⟨sub_mem (zsmul_mem m.1 _) (w915672 _), R.w486617 _⟩))).le)
  have T : ∀ i (s : ℤ), s = 1 ∨ s = -1 → Q R.ω (s • y i) (s • y i) = 2 * g ∧ ∃ e ∈ 𝔲, ∃ f, R.w279396 ⊤ (s • R.ω (k i)) (s • y i) e f := fun i s a => by
    obtain ⟨t, -, v, -⟩ := t i
    obtain ⟨k', r⟩ := E.neg (k i)
    have : Q R.ω (y i) (y i) = 2 * g := by rw [v, t.v224196, mul_comm]
    have T : R.w279396 ⊤ _ _ _ _ := ⟨t.t, trivial, trivial, (w816339.w171985 E t.v779951.1 t.v224196 this).2 _ t.w574703,
      r ▸ (w816339.w171985 E t.symm.v779951.1 (r ▸ t.symm.v224196) (by simpa using this)).2 _ (r ▸ t.wf)⟩
    rcases a with rfl | rfl
    exacts [⟨by simpa using this, _, t.w470490, _, by simpa using T⟩, ⟨by simpa using this, _, t.w187845, _, by simpa using T.symm⟩]
  have ln : ∀ j z, R.ω j ≠ 0 → z ≠ 0 → R.w654877 ⊤ (R.ω j) z → z ∈ 𝔲 → R.B j ∈ 𝔲 := fun j z a c w u => by
    obtain ⟨_, f, t, -⟩ := w816339.w982430 c w a
    obtain ⟨s, q⟩ := t.v532100 w800773 R.w597917 trivial (R.w821038 j)
    exact q ▸ 𝔲.smul_mem _ u
  have w236842 : ∀ j, R.B j ∉ 𝔲 → ∀ i (s : ℤ), s = 1 ∨ s = -1 → s * R.ω j ⬝ᵥ y i < 2 := fun j x i s a => not_le.1 fun l => by
    obtain ⟨q, e, u, f, t⟩ := T i s a
    have z : R.ω j ≠ 0 := fun z => by simp [z] at l
    obtain ⟨c, p, p'⟩ := E.w255345 j z
    obtain rfl := p.eq R.w453116 trivial (q.trans p'.symm).le (by simpa using l)
    exact x (ln j e z t.t.e_ne_zero ((dotProduct_eq _ _ fun x => mul_left_cancel₀ (p.v585129 R.w453116).ne'
      ((t.v779951.2.2 x trivial).symm.trans (p.2.2 x trivial)) : s • R.ω (k i) = R.ω j) ▸ t.w574703) u)
  have w022064 : ∀ (v : Fin (n + 1) → ℤ) j, R.ω j ≠ 0 → R.ω j = ∑ i, v i • R.ω (k i) → R.B j ∈ 𝔲 := fun v j a c => by
    induction l : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v j with | _ l ih =>
    obtain ⟨i, -, p⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := fun _ => 0) (g := fun i => v i * R.ω j ⬝ᵥ y i)
      (Finset.sum_const_zero.trans_lt (((mul_pos_iff_of_pos_left G).1 (by
        rw [c, ← w905775]
        exact not_le.1 fun z => a (funext fun i => by
          have := w905775 v (Pi.single i 1)
          rw [w196408 R.w453116 z, ← c] at this
          simpa [G.ne'] using this))).trans_eq (c1 _ v)))
    have st : ∀ s : ℤ, s = 1 ∨ s = -1 → 0 < s * R.ω j ⬝ᵥ y i → (v i - s).natAbs < (v i).natAbs → R.B j ∈ 𝔲 := fun s s1 p q => by
      obtain ⟨-, e, u, f, t⟩ := T i s s1
      have w := (R.w821038 j).v056009 t.wf
      have o := fun o => R.B.ne_zero j (low t.t (by rw [R.w821038 j _ t.v509008, R.w751247, dotProduct_smul, smul_eq_mul]) o p)
      obtain ⟨j', r⟩ := w.ex o
      replace r := R.v653153 r
      rcases eq_or_ne (R.ω j') 0 with z | z
      · exact ln j e a t.t.e_ne_zero (neg_add_eq_zero.1 (r.symm.trans z) ▸ t.w574703) u
      have := ih (∑ x, ((v - Pi.single i s : Fin (n + 1) → ℤ) x).natAbs) (LT.lt.trans_eq (Finset.sum_lt_sum (fun x _ => by
        rcases eq_or_ne x i with rfl | d
        · simpa using q.le
        simp [d]) ⟨i, Finset.mem_univ _, by simpa using q⟩) l) (v - Pi.single i s) j' z (by
          simp [r, c, sub_smul, Pi.single_apply, neg_add_eq_sub]) rfl
      by_contra x
      have w838305 := w236842 j x i s s1
      refine x (ln j _ a (fun o => R.B.ne_zero j' (low t.symm.t (k := 2 - s * R.ω j ⬝ᵥ y i) (by
        rw [R.w821038 j' _ t.symm.v509008, R.w751247, r, add_dotProduct, t.symm.v224196, dotProduct_neg, dotProduct_smul]; rfl) o (by omega)))
        (by convert (R.w821038 j').v056009 t.w574703 using 1; rw [r, add_neg_cancel_left]) (𝔲.lie_mem u this))
    rcases mul_pos_iff.1 p with p | p
    exacts [st 1 (.inl rfl) (by omega) (by omega), st (-1) (.inr rfl) (by omega) (by omega)]
  obtain ⟨x, x1, w838305⟩ : ∃ x ∈ 𝔲 ⊓ H, ∀ u, δ * R.w u x = (u ⬝ᵥ ∑ j, (Y *ᵥ Pi.single 0 1) j • y j : ℤ) :=
    ⟨_, LieSubalgebra.smul_mem _ (δ : ℂ)⁻¹ ⟨w915672 _, R.w486617 _⟩, fun u => by
      rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (Int.cast_ne_zero.2 d0), R.w751247]⟩
  have ev : ∀ (x z : 𝔤) (n : ℤ), ⁅x, z⁆ = (n : ℂ) • z → z ∈ v817048 x := fun x z n a => Submodule.mem_iSup_of_mem n (End.mem_eigenspace_iff.2 a)
  have le : 𝔲.toSubmodule ⊔ (maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule ≤ v817048 x := sup_le (w902116 b (K := w614498 x) fun i => by
    have : R.w (R.ω (k i)) x = (Pi.single 0 1 : Fin (n + 1) → ℤ) i :=
      mul_left_cancel₀ (Int.cast_ne_zero.2 d0) (by rw [w838305, w383179, Int.cast_mul])
    exact ⟨ev _ _ _ (this ▸ (t i).1.w574703 x x1), ev _ _ (-_) (by rw [Int.cast_neg, ← this, (t i).1.wf x x1]; simp)⟩)
    fun z a => ev _ _ 0 (by simpa using a ⟨x, x1.1⟩)
  have w983981 : ∀ j, R.B j ∈ 𝔲.toSubmodule ⊔ (maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule ∨ ∃ t : ℤ, 2 * R.w (R.ω j) x = (2 * t + 1 : ℤ) := fun j => by
    have z0 : R.w654877 𝔲 0 (R.B j) → R.B j ∈ 𝔲.toSubmodule ⊔ (maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule := fun w => by
      obtain ⟨s, s1, s2⟩ := w460362 (N := (𝔲 ⊓ H).toSubmodule) (R.w556644 nd sc) (killingForm ℂ 𝔤 (R.B j))
      exact Submodule.mem_sup.2 ⟨s, s1.1, _, fun z => w481399 nd sc E nm b (fun x m => by simp [w x m, R.w085426 x m.2 s s1.2])
        (fun i => by simp [s2 _ ((t i).2.1 ▸ (t i).1.v509008)]) z z.2, add_sub_cancel _ _⟩
    by_cases u : R.B j ∈ 𝔲
    · exact .inl (Submodule.mem_sup_left u)
    refine (d2 (fun i => R.ω (k i) ⬝ᵥ μ) (fun i => R.ω j ⬝ᵥ y i) (fun i => m.2.1 _) (fun i => by
      have := w236842 j u i 1 (.inl rfl); have := w236842 j u i (-1) (.inr rfl); omega) (by
      have := w905775 (Y *ᵥ fun i => R.ω (k i) ⬝ᵥ μ) μ
      rw [← mu, map_smul, LinearMap.smul_apply, E.w225675 m.2.1 m.2.2, sum_dotProduct] at this
      simp only [smul_dotProduct] at this
      exact this.symm) ⟨_, by rw [← c1, ← mu, dotProduct_smul]; rfl⟩).imp (fun ⟨v, q⟩ => z0 ?_) fun ⟨s, q⟩ => ⟨s,
        mul_left_cancel₀ (Int.cast_ne_zero.2 d0) (by rw [mul_left_comm, w838305, c1]; exact_mod_cast q)⟩
    rcases eq_or_ne (R.ω j) 0 with z | z
    · exact z ▸ R.w821038 j
    obtain ⟨c, p, p'⟩ := E.w255345 j z
    have a : ∀ i, Q R.ω (y i) (∑ i, v i • y i) = g * R.ω j ⬝ᵥ y i := fun i => by rw [(t i).2.2.1, c2, ← q]
    have a' : Q R.ω (∑ i, v i • y i) (∑ i, v i • y i) = g * R.ω j ⬝ᵥ ∑ i, v i • y i := by
      rw [LinearMap.map_sum₂, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul₂, a, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    have o := (w828684 _).trans_eq (v005914 (ω := R.ω) (∑ i, v i • y i) c 1 1)
    have o' := p.2.2 (∑ i, v i • y i) trivial
    rw [p'] at o o'
    rcases le_or_gt 2 (R.ω j ⬝ᵥ ∑ i, v i • y i) with l | l
    · obtain rfl := p.eq R.w453116 trivial (by linarith) l
      exact (u (w022064 v j z (dotProduct_eq _ _ fun x => mul_left_cancel₀ G.ne' (by
        have := p.2.2 x trivial
        rw [p', w905775] at this
        linarith)))).elim
    obtain o | o := E.w750059 (x := ∑ i, v i • y i) (a'.trans_lt (mul_comm g 2 ▸ mul_lt_mul_of_pos_left l G))
    · exact (R.w821038 j).v376620 fun x m => by simpa using (sp (R.w (R.ω j)) (fun i => by simpa [o, G.ne', R.w751247] using a i) x m).symm
    rcases E.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
  have co : ∀ (z : 𝔤) (n : ℤ) j, ⁅x, z⁆ = (n : ℂ) • z → R.B.repr z j ≠ 0 → R.w (R.ω j) x = n := fun z n j a o =>
    mul_right_cancel₀ o ((R.co x1.2 _ _).symm.trans (by simp [a]))
  refine ⟨(2 : ℂ) • x, H.smul_mem _ x1.2, eq_top_iff.2 (R.B.span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))),
    (inv_smul_smul₀ (two_ne_zero' ℂ) x).symm ▸ le.antisymm' (iSup_le fun n z a => R.B.sum_repr z ▸ sum_mem fun j _ => ?_)⟩
  · rcases w983981 j with a | ⟨s, a⟩
    · exact (iSup_le fun n z a => ev _ _ (2 * n) (by
        rw [smul_lie, show ⁅x, z⁆ = _ from End.mem_eigenspace_iff.1 a, smul_smul, Int.cast_mul]; rfl) : v817048 x ≤ _) (le a)
    exact ev _ _ _ (by rw [← a, smul_lie, R.wt j x x1.2, smul_smul])
  by_cases o : R.B.repr z j = 0
  · simp [o]
  refine Submodule.smul_mem _ _ ((w983981 j).resolve_right fun ⟨s, q⟩ => ?_)
  rw [co z n j (End.mem_eigenspace_iff.1 a) o] at q
  have : 2 * n = 2 * s + 1 := by exact_mod_cast q
  omega

end w581521.LT.R
