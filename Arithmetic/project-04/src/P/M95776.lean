import P.M00897
import P.M82018
import P.M76646
set_option autoImplicit false

noncomputable section
namespace w258468.w069090.V
open IntermediateField Set Module MvPolynomial w803620 w258468.w935823.W w258468.W
open Submodule (span)
open Fintype (card)
open scoped Pointwise
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (w676138 : w803620.w846000) (w269440 : w803620.w866873) (f : w387038 z D)
include w676138 w269440 f
theorem w455305 (e : adjoin k (range z)) {c : ℕ} (h : H k z c (algebraMap _ K e)) : ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ card σ * c ∧ aeval z Q = algebraMap _ K e := by
  have := f.fin
  have t := w719281.w749342 w676138 w269440 f (h := algebraMap _ K e) (N := c) (fun π O _ q => h O fun a => (O.valuation_le_one_iff _).1 (by simpa using q.1 (C a))) fun O d _ => h O d.2
  have n0 : (finrank (adjoin k (range z)) K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have u := Submodule.smul_mem _ (finrank (adjoin k (range z)) K : k)⁻¹ t
  rw [Algebra.trace_algebraMap, show ((finrank (adjoin k (range z)) K • e : adjoin k (range z)) : K) = (finrank (adjoin k (range z)) K : k) • algebraMap _ K e from
    (map_nsmul (algebraMap (adjoin k (range z)) K) _ e).trans (Nat.cast_smul_eq_nsmul k _ _).symm, inv_smul_smul₀ n0] at u
  obtain ⟨Q, a, b⟩ := w740347.w196953.J.pp.1 u
  exact ⟨Q, a, by first | exact b | exact b.symm⟩
theorem rel {s c : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s) {φ θ : K} (w425015 : φ ≠ 0) (h1 : H k z c φ) (h2 : H k z c (φ * θ)) : ∃ P ≠ (0 : MvPolynomial (Option σ) k),
    P.totalDegree ≤ card σ * ((c * s + c) * s) + s * (card σ * (c * s) + 1) ∧ aeval (Option.elim · θ z) P = 0 := by
  have := f.fin
  have := w684624 k K
  obtain ⟨r, ψ, w575353, e, h3, h4⟩ := v111333 h1 w425015
  have ha := (h3.mono (Nat.mul_le_mul_left c hs)).mul h2
  rw [← mul_assoc, ← e] at ha
  have i := IsIntegral.of_finite (adjoin k (range z)) (algebraMap _ K r * θ)
  have dl := (minpoly.natDegree_le (A := adjoin k (range z)) (algebraMap _ K r * θ)).trans hs
  obtain ⟨R, d1, e1⟩ := w455305 w676138 w269440 f r (h4.mono (Nat.mul_le_mul_left c hs))
  choose Q d2 e2 using fun n => w455305 w676138 w269440 f (c := (c * s + c) * s) _ fun O o => (v010477 ha O o n).trans ((pow_mul _ _ _).symm.trans_le
    (pow_le_pow_right₀ (w017923 z O) (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dl))))
  have m := minpoly.ne_zero i
  have v := minpoly.aeval (adjoin k (range z)) (algebraMap _ K r * θ)
  generalize minpoly (adjoin k (range z)) (algebraMap _ K r * θ) = χ at dl e2 m v
  have ev : ∀ t : K, aeval (Option.elim · t z) (∑ n ∈ Finset.range (χ.natDegree + 1), rename some (Q n) * (rename some R * X none) ^ n) = Polynomial.aeval (algebraMap _ K r * t) χ := fun t => by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_mul, aeval_rename, aeval_rename, aeval_X, Algebra.smul_def, ← e2, ← e1]
    rfl
  refine ⟨_, fun q => Polynomial.map_ne_zero (f := algebraMap _ K) m (Polynomial.funext fun t => ?_), totalDegree_finsetSum_le fun n l => ?_, (ev θ).trans v⟩
  · have := ev ((algebraMap _ K r)⁻¹ * t)
    rwa [q, map_zero, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).2 w575353), eq_comm, ← Polynomial.eval_map_algebraMap, ← Polynomial.eval_zero (x := t)] at this
  · exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (d2 n)) ((totalDegree_pow _ _).trans (Nat.mul_le_mul ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans dl)
      ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans d1) (totalDegree_X _).le)))))
omit w676138 w269440 f
def w010438 (s : ℕ) : ℕ := s * (((s + 1) * s + (s + 1)) * s) + s * (s * ((s + 1) * s) + 1)
def w591178 (N B m a : ℕ) : ℕ := (N * (B * N * a + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem w246440 (s : ℕ) : (s + 2) ^ w591178 (s + 1) (w010438 s) s s ≤ w199358 6 (100 ^ 1) s := by
  have a : w488775 6 10 s (s + 1) := .v639272 .v570375
  have b : w488775 6 10 s (w010438 s) := .add (.mul .v570375 (.mul (.add (.mul (.v639272 .v570375) .v570375) (.v639272 .v570375)) .v570375)) (.mul .v570375 (.v639272 (.mul .v570375 (.mul (.v639272 .v570375) .v570375))))
  generalize w010438 s = B at b
  have t : w488775 6 20 s ((s + 1) * (B * (B + B))) := .mul a.mono (.mul b.mono (.add b.mono b.mono))
  exact w488775.mono (j := 40) (.pow (.v639272 .v570375) (.add (.mul (.add (.mul a.mono (.add (.add (.mul (.mul b.mono a.mono) .v570375) (.mul (.v639272 (.mul t.mono b.mono)) .v570375)) (.mul b.mono b.mono))) t.mono) b.mono)
    (.mul (.v639272 b.mono) b.mono)))
theorem w301269 (w676138 : w803620.w846000) (w269440 : w803620.w866873) (eta : w803620.w584885) : w258468.V.w811198 := by
  refine ⟨_, w246440, ?_⟩
  rintro s k K _ _ _ _ - σ _ _ z D f ⟨hn, -, hs, θ, top, φ, w425015, hφ⟩ m hm
  classical
  obtain ⟨ξ, w423520⟩ : ∃ ξ : Fin (card (Option σ)) → K, range ξ = insert θ (range z) := ⟨w258468.V.v688623 (Option.elim · θ z), ((Fintype.equivFin _).symm.surjective.range_comp _).trans (Option.range_eq _)⟩
  have hN : card (Option σ) ≤ s + 1 := Fintype.card_option.trans_le (Nat.succ_le_succ hn)
  have p1 : ∀ n, ∀ a ∈ span k (insert 1 (range ξ)) ^ n, H k z ((s + 1) * n) (φ ^ n * a) := fun n a q O o => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (w719281.w280421 o q)).trans ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left' ?_ n))
    refine (mul_le_mul' le_rfl (w161048 (γ := ht ![θ] O * ht z O) (one_le_mul (w017923 _ _) (w017923 _ _)) fun i => ?_)).trans ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul' (hφ O o) le_rfl).trans_eq (pow_succ _ _).symm))
    rcases w423520.le ⟨i, rfl⟩ with e | ⟨j, e⟩
    exacts [e ▸ (w647261 ![θ] O 0).trans (le_mul_of_one_le_right' (w017923 _ _)), e ▸ (w647261 z O j).trans (le_mul_of_one_le_left' (w017923 _ _))]
  have p2 : ∀ a ∈ span k (insert 1 (range ξ)), H k z (s + 1) (φ * a) := fun a q => by simpa only [pow_one, mul_one] using p1 1 a ((pow_one (span k (insert 1 (range ξ)))).ge q)
  obtain ⟨d, d0, hd⟩ := w719281.w136743 w676138 w269440 f eta (B := w010438 s) (m := m) (a := s) rfl rfl ξ (w423520 ▸ subset_insert _ _) (w423520 ▸ top) fun a q =>
    (rel w676138 w269440 f hs w425015 (by simpa only [mul_one] using p2 1 (Submodule.subset_span (.inl rfl))) (p2 a (Submodule.span_mono (subset_insert _ _) q))).imp fun P h => ⟨h.1, h.2.1.trans (by unfold w010438; gcongr), h.2.2⟩
  replace hd : ∀ g, w161820 D m (fun O => ht z O ^ s) g → d * g ∈ span k (insert 1 (range ξ)) ^ w591178 (card (Option σ)) (w010438 s) m s := fun g q =>
    hd g fun O o => (q O o).mono (pow_le_pow_left' (w942054 (w423520 ▸ subset_insert _ _)) s)
  have lc : w591178 (card (Option σ)) (w010438 s) m s ≤ w591178 (s + 1) (w010438 s) s s := by
    unfold w591178
    gcongr
  generalize w591178 (card (Option σ)) (w010438 s) m s = c at hd lc
  generalize w591178 (s + 1) (w010438 s) s s = c' at lc
  refine ⟨?_, fun g g' q q' => ?_⟩
  · have e : span k (insert 1 (range ξ)) ^ c = span k ((insert 1 (Finset.univ.image ξ) ^ c : Finset K) : Set K) := by simp [Submodule.span_pow]
    have : Module.Finite k (span k (insert 1 (range ξ)) ^ c :) := e ▸ inferInstance
    refine (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k d).restrict (p := w392597 D m) fun g q => hd g fun O o => (w106561.1 q O o).mono (one_le_pow₀ (w017923 _ _)))
      fun a b h => Subtype.ext (mul_left_cancel₀ d0 (congrArg Subtype.val h))).trans (e ▸ (finrank_span_finset_le_card _).trans (Finset.card_pow_le.trans ?_))
    exact (Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ((Finset.card_fin _).trans_le hN)))) c).trans (Nat.pow_le_pow_right (by omega) lc)
  by_cases w586492 : g' = 0
  · exact ⟨1, one_ne_zero, fun O _ => by
      rw [map_one, one_mul]
      exact w161048 (one_le_pow₀ (w017923 _ _)) fun i => by simp [w586492]⟩
  have l : (s + 1) * c ≤ (s + 2) ^ c' := (Nat.mul_le_mul (Nat.le_succ _) lc).trans (Nat.mul_le_pow (by omega) _)
  refine ⟨φ ^ c * (d * g'), mul_ne_zero (pow_ne_zero _ w425015) (mul_ne_zero d0 w586492), fun O o => ?_⟩
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := w549013 ![g / g'] O <;> rw [← e, ← map_mul]
  · exact (mul_one (φ ^ c * (d * g'))).symm ▸ (p1 c _ (hd g' q')).mono l O o
  · rw [Matrix.cons_val_fin_one, mul_assoc, mul_assoc, mul_div_cancel₀ _ w586492]
    exact (p1 c _ (hd g q)).mono l O o
end w258468.w069090.V
