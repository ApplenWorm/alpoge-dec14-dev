import P.M14075
import P.M06671

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric w399838.H w399838.H.G
open w399838.K (Sc w219439 o097893)
open w810138.w527224 (w488775 w175802 v968609 w575020 w879376 w225690)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w581521.N (v298013)
open w581521.L (w656176)
variable {s : Sc} {D : w063846}
theorem w635771 {c : ℕ} (h : w139887 D c) : ∀ (g : w207321) (R : w682678 D g) (a : w901829 g), a.v014755 → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact w318824 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.w464246 j).comp ha.2.1 ha.2.2) t b)
theorem w501336 {c : ℕ} (u : w139887 D c) : w047042 D c := fun g R k a ha => by
  have h := w635771 u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, w569935, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => w575020.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := w879376.1 hb
      have r := h1.1
      have w911673 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ w911673 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) w911673, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact w149456 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : w175802 v393366 (L.length * (k + 1) + 1) a (a.v481252 L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact w225690.2 (w017987 ha rfl rfl fun t _ => (w463849 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (w569935 δ List.mem_cons_self)).trans (w952314 (ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (w225690.2 (w017987 (b := a.v481252 (δ.1 * L.prod.1)) (w920725 (w920725 ha _) _) rfl rfl fun t ht =>
          (w230189 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.v758983 (by gcongr) (w017987 (w920725 ha _) rfl rfl fun _ _ => rfl)
end w581521.w399875.w497977

namespace w581521.w399875.Ab
open Matrix w581521.L w581521.w063846 w581521.w234091.w006108 Filter w399838.H.G
open w399838.K (Sc w219439 o097893)
open w581521.v286093 (w680328)
open w810138 (w163463)
open w810138.w527224 (w488775 w385141)
open w810138.w527224.G (w006661 w267958 w129098 w418729 w292773 w001993 w021302 w953059 w777029 w379283 w811561 w283160 w402807 w899084
  w307545)
variable {s : Sc} {D : w063846}
theorem w508550 (w476996 : Z s D) : w213904 s 15 (w838500 D) := by
  have := w476996.o153732
  let W := (w825663 D.L ℤ).det • (w825663 D.L ℤ).adjugate
  have he := ((((w622715.v910903 (s := s) (w := fun (p : w427199 D.n ℝ × w427199 D.n ℝ) B => w488775 B p.1 ∧ w488775 B p.2) fun _ _ => And.left).v153197
    (.const (C := w678029 W) w476996.w)).v153197 (w622715.v910903 fun _ _ => And.right).v159054).v153197 (.const w476996.w595371.1)).up 3
  unfold w622715 w399838.H.w641763 at he
  have := w219439.v836415 (s := s) (j := 3)
  generalize s.v836415 3 = e at *
  obtain ⟨c, _, hc⟩ := w153357 s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((w825663 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (w084195 (R := ℝ) D.mem))
  have w638097 : w678029 W * w825663 D.L ℝ = ((w825663 D.L ℤ).det : ℝ) ^ 2 • 1 := (w064635 W (w825663 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← w957317]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have w910061 : ∀ a b, ((a * W * bᵀ * w825663 D.L ℤ).trace : ℤ) = w283160 (w678029 W) (w825663 D.L ℝ) (w678029 a) (w678029 b) := fun a b => by
    rw [← w812610]
    change (w678029 _).trace = _
    rw [w064635, w064635, w064635]
    rfl
  refine ⟨c, ⟨o097893 s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := v286093.w716345 o.1
  have w087246 := v489398 w638097 o.1
  have c0 : Commute (ad D.L ℝ y) (w678029 v) := sub_eq_zero.1 ((w136136 p o y).2 o.2.2)
  have c1 : w178655 D.L y * w678029 v = w678029 v * w178655 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (w427199 D.n ℝ) := LinearMap.mulRight ℝ (w678029 v) - LinearMap.mulLeft ℝ (w678029 v)
  have hφ : ∀ z, φ (w678029 z) = w678029 (z * v - v * z) := fun z => by rw [w902903, w064635, w064635]; rfl
  let w985113 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * w825663 D.L ℤ).trace
  let w195340 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * w825663 D.L ℤ).trace
  have := w810138.w527224.w602365 _ (w283160 (w678029 W) (w825663 D.L ℝ)) (LinearMap.mulRight ℝ (w178655 D.L y) ∘ₗ LinearMap.mulLeft ℝ (w178655 D.L y)) φ n
    (fun i => w678029 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix w985113) ((Int.castRingHom ℝ).mapMatrix w195340)
    (fun u w => (w087246 u w).trans ((congrArg _ (w811561 (w777029 hH.inv.posSemidef) (w419095 o.1) _ _)).trans (w087246 w u).symm))
    (fun u hu => (mul_pos δ0 (w379283 hH.inv hH hu)).trans_eq (w087246 u u).symm)
    (LinearMap.ext fun z => by
      change w178655 D.L y * (z * w678029 v - w678029 v * z) * w178655 D.L y =
        w178655 D.L y * z * w178655 D.L y * w678029 v - w678029 v * (w178655 D.L y * z * w178655 D.L y)
      linear_combination (norm := noncomm_ring) -(w178655 D.L y * z * c1) - c1 * z * w178655 D.L y)
    (fun u => (w087246 _ _).trans_le ((mul_le_mul_of_nonneg_left ((w402807 hH (v918797 p) (w182631 p o) (w837989 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (w087246 u u).symm)))) li
    (fun i => w074442 x ▸ w481826 o.1 st (w696644 ⟨i, rfl⟩)) (fun i j => ⟨w910061 _ _, by rw [hφ, hφ]; exact w910061 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (w237358 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix w985113).adjugate * (Int.castRingHom ℝ).mapMatrix w195340).trace =
      ((w985113.adjugate * w195340).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(w985113.adjugate * w195340).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have w747348 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix w985113 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := w953059 (he (w678029 (x i), w678029 (x j)) B hB ⟨w001993.2 (hx i), w001993.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (w910061 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) w747348
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : w427199 m ℤ}, w385141 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (w899084 _ fun i j =>
      t (w307545 (w307545 (w307545 (w057585 (hl i)) W) (x j * v - v * x j)ᵀ) (w825663 D.L ℤ))))
end w581521.w399875.Ab
