import P.M99403
import P.M85983

set_option autoImplicit false
namespace w258468.w058555
open MvPolynomial w341306.w618655
variable {ι k K L : Type} [Field k] [Field K] [Field L]
theorem w951711 (w : ℕ) (m : ι →₀ ℕ) (h : (m.sum fun _ e => e) ≤ w) : ∃ u : Fin w → Option ι, ∀ y : ι → k, (m.prod fun i e => y i ^ e) = ∏ l, (u l).elim 1 y := by
  by_cases z : m = 0
  · exact ⟨fun _ => none, by simp [z]⟩
  obtain ⟨i, n⟩ := Finsupp.ne_iff.1 z
  rw [← Finsupp.sub_add_single_one_cancel n] at h ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨u, e⟩ := w951711 w _ (Nat.le_of_succ_le_succ h)
    refine ⟨Fin.cons (some i) u, fun y => ?_⟩
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _, Finsupp.prod_single_index (h := fun i e => y i ^ e) (pow_zero _), e, pow_one,
      Fin.prod_univ_succ, mul_comm]
    rfl
variable [Fintype ι] {S : Set (ι → k)}
theorem w683382 (y₀ : S) (w : ℕ) : ∃ g : ℕ → S, ∀ P : MvPolynomial ι k, P.totalDegree ≤ w → (∀ j < (Fintype.card ι + 1) ^ w, eval (g j).1 P = 0) → ∀ y ∈ S, eval y P = 0 := by
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' k fun (y : S) (u : Fin w → Option ι) => ∏ l, (u l).elim 1 y.1
  have := li.finite
  have := Fintype.ofFinite κ
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin ((Fintype.card ι + 1) ^ w)) (li.fintype_card_le_finrank.trans_eq (by simp))
  refine ⟨Function.extend (Fin.val ∘ e) a fun _ => y₀, fun P d h y m => ?_⟩
  choose! u hu using fun m (o : m ∈ P.support) => w951711 (k := k) w m ((le_totalDegree o).trans d)
  have v : ∀ y : ι → k, (∑ m ∈ P.support, P.coeff m • LinearMap.proj (u m) : ((Fin w → Option ι) → k) →ₗ[k] k) (fun u => ∏ l, (u l).elim 1 y) = eval y P := fun y => by
    rw [eval_eq, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun m o => congrArg (P.coeff m * ·) (hu m o y).symm
  refine (v y).symm.trans ((Submodule.span_le (p := LinearMap.ker _)).2 (Set.range_subset_iff.2 fun c => (v _).trans ?_) (sp.ge (Submodule.subset_span ⟨⟨y, m⟩, rfl⟩)))
  have := h _ (e c).2
  rwa [show ((e c : Fin _) : ℕ) = (Fin.val ∘ e) c from rfl, (Fin.val_injective.comp e.injective).extend_apply] at this
theorem v519385 (n : S.Nonempty) {b : ℕ} (e : Fintype.card ι + 1 ≤ b) (l : 2 ≤ b) : ∃ x : ℕ → ι → k, (∀ i, x i ∈ S) ∧
    ∀ w, ∀ P : MvPolynomial ι k, P.totalDegree ≤ w → ((∀ y ∈ x '' Set.Iio (b ^ (w + 1)), eval y P = 0) ↔ ∀ y ∈ S, eval y P = 0) := by
  choose g h using w683382 ⟨_, n.some_mem⟩
  refine ⟨fun i => g (b.log i) (i - b ^ b.log i), fun i => Subtype.prop _, fun w P d => ⟨fun u => h w P d fun j p => ?_, fun u => Set.forall_mem_image.2 fun i _ => u _ (Subtype.prop _)⟩⟩
  have q : b ^ w + j < b ^ (w + 1) := (Nat.add_lt_add_left (p.trans_le (Nat.pow_le_pow_left e w)) _).trans_le ((mul_two _).ge.trans (Nat.mul_le_mul_left _ l))
  have := u _ ⟨b ^ w + j, q, rfl⟩
  simp only [Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ j) q, Nat.add_sub_cancel_left] at this
  exact this
variable (φ : K →+* L) {n : ℕ} {y : ι → K} {t : K}
theorem val : Val n y t → Val n (φ ∘ y) (φ t) := fun ⟨P, w, e⟩ => ⟨P, w, (comp_aeval_apply y φ.toIntAlgHom P).symm.trans (congrArg φ e)⟩
theorem w972899 : w787591 n y t → w787591 n (φ ∘ y) (φ t) := fun ⟨s, o, a, b⟩ => ⟨φ s, (map_ne_zero φ).2 o, val φ a, map_mul φ s t ▸ val φ b⟩
theorem v784864 : w851393 n y t → w851393 n (φ ∘ y) (φ t) := fun ⟨a, o, v, e⟩ => ⟨φ ∘ a, fun z => o (funext fun i => (map_eq_zero φ).1 (congrFun z i)), fun i => val φ (v i), by simpa using congrArg φ e⟩
omit [Fintype ι] in
theorem w733208 [Algebra k K] {ψ : k →+* L} (h : ψ = φ.comp (algebraMap k K)) (x : ι → K) (Q : MvPolynomial ι k) : eval (φ ∘ x) (map ψ Q) = 0 ↔ aeval x Q = 0 := by
  rw [← map_eq_zero φ, map_aeval, eval_map, h]
  rfl
theorem w715738 [CharZero K] [CharZero L] {T : Set L} (h : AlgebraicIndepOn ℚ id T) (m : ∀ w, φ w ∈ IntermediateField.adjoin ℚ T) (S : Finset K) : Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] ℚ) := by
  obtain ⟨x, e⟩ := w803620.w301416.w529103 h (fun s : (S : Set K) => φ s) fun _ => m _
  rw [Algebra.adjoin_eq_range]
  exact ⟨(Ideal.Quotient.liftₐ _ (aeval x) fun P p => e P ((comp_aeval_apply _ φ.toRatAlgHom P).symm.trans ((map_eq_zero φ).2 p))).comp (Ideal.quotientKerEquivRange _).symm.toAlgHom⟩
theorem w395834 [Algebra K L] (F : IntermediateField K L) (h : Module.rank K F ≤ n) : ∃ α : Fin n → L, ∀ x ∈ F, x ∈ Submodule.span K (Set.range α) := by
  have := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  have l := Module.finrank_le_of_rank_le h
  refine ⟨Function.extend (Fin.castLE l) (fun i => Module.finBasis K F i) 0, fun x m => ?_⟩
  rw [show x = F.val (∑ i, _) from congrArg Subtype.val ((Module.finBasis K F).sum_repr ⟨x, m⟩).symm, map_sum]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (Fin.castLE_injective l).extend_apply _ _ i⟩)
theorem v923275 [Algebra K L] {N : ℕ} (κ : Fin n → L) (x : ℕ → Fin N → L) (h : ∀ i j, x i j ∈ Submodule.span K (Set.range κ)) :
    ∃ e : ℕ → K, ∀ i (j : Fin N), ∑ l, κ l * algebraMap K L (e ((Nat.pair i j).pair l)) = x i j := by
  choose c e using fun i j => (Submodule.mem_span_range_iff_exists_fun K).1 (h i j)
  have u : Function.Injective fun p : ℕ × Fin N × Fin n => (Nat.pair p.1 p.2.1).pair p.2.2 := fun p q o => by
    simp only [Nat.pair_eq_pair, Fin.val_inj] at o
    exact Prod.ext o.1.1 (Prod.ext o.1.2 o.2)
  exact ⟨Function.extend (fun p : ℕ × Fin N × Fin n => (Nat.pair p.1 p.2.1).pair p.2.2) (fun p => c p.1 p.2.1 p.2.2) 0, fun i j => (Finset.sum_congr rfl fun l _ => by rw [u.extend_apply _ _ (i, j, l), Algebra.smul_def, mul_comm]).trans (e i j)⟩
end w258468.w058555
