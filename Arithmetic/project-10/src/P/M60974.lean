import P.M98974
import P.M34780

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w439130.E.v692232.w727035
open w439130.E.v692232

open w548559 w548559.w992120 in
theorem w162354 : w837412 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := w701961 (A := v174850 n m) (C := Option (Fin q) × w895908 p n m l c T)
    (k := k) (fun a => a.wt (w544706 p)) (fun cc => w499190 p n m l c T cc.2) hx0 hx1
    (by rw [w990455]; simpa [v296260] using hx)
    (fun cc a' => v152324 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => w648972 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * v152324 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨v185148 u, w284890 hu0, w087870 u, ?_, fun b i => w920545 (hsome b) i,
    fun b e i0 i => w845383 (B' b) e i0 i (w478423 (hsome b) i),
    fun b e i0 => w195994 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w087870 u) hd
  have w974735 : ∀ i, a.wt (w587820 p i) ≤ (l + c) * T := fun i => by
    have := w920545 hnone i (v602423 a) (by rwa [v834731, w323136])
    rwa [w862201] at this
  rw [w862201, w680238]
  calc ∑ i, a.wt (w587820 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => w974735 i
    _ = n * ((l + c) * T) := by simp

open w357961.w560388.w846893 in
theorem w784449 : w535304 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (w295993.w195560 (WittVector p K))
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w404670 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), w299747.2 ⟨fun i => w606670.2 fun a ha => ?_, ?_⟩⟩
  · have w974735 := hP.up 0 i
    rw [show w295993.w195560 (WittVector p K) 0 = 1 from rfl, w548559.v834731, w548559.w323136] at w974735
    have hinj : Function.Injective fun v : v973332 (w158898 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := w974735 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [w295993.w821036, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he w270717
    refine w201001.2 fun I a ha => ?_
    have h := w295993.w053200 hP v (Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg w404670 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [w295993.w846341, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w439130.E.v692232.w727035
