import P.M26805
import P.M41291

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w240050.w765502
open Matrix Complex Filter Topology Set Pointwise
open w964983.P (w350410 v207317)
variable {D : w063846} {r j : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {f : w585939 D} {p : w295602 D.n ℝ}

theorem w445160 (h : D.w750543 f) (m : ∀ i, (θ · i) ∈ D.w414667) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.w414667 := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (v207317 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (v207317 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem w395860 {r₀ l : ℝ} {𝒜 : Set (w427199 D.n ℚ)} (w575353 : 0 < r₀) (l1 : 1 < l)
    (w321856 : ∀ r ≥ r₀, w283160 D p (l * r) ⊆ ⋃ a ∈ 𝒜, (w343542 a).mulVec '' w283160 D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ w283160 D p r₀, w343542 w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ w283160 D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ w283160 D p r₀, w343542 w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.w261683, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (w321856 _ (le_mul_of_one_le_left w575353.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.w932100, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const w575353).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem w658775 {S : Set (w427199 D.n ℚ)} (o : w872068 D 1) (h : ∀ a ∈ S, w872068 D a) (m : ℕ) : ∀ w ∈ S ^ m, w872068 D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact w769822.w697218 (ih a s) (h b t)

theorem w100606 (cn : w964983.w731612) (w648164 : w410158) (w040329 : w650551) (w979629 : w291498) (rk : w094337) (w384715 : w705571) (w925231 : w846882) (w583709 : w560928) (w059456 : F.w406020)
    (el : w159209) (w510753 : w792173) (e1 : w024612) : w944014 := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 w087246 w105579
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D).2.2 ⊤ _ ⟨w350410, fun _ _ _ _ => trivial, L.w889875⟩⟩
  obtain ⟨U, u, R⟩ := w510753 D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, w321856⟩ := (w925231 D p hp.1).2.2.2 U u
  have w425014 := fun g (h : w872068 D g) => w240050.K.w011259 h.1
  have w136914 : ∀ g, w872068 D g → ∀ x, w343542 g⁻¹ *ᵥ w343542 g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (w240050.K.w903344 h.1), one_mulVec]
  have wd := w395860 ((Nat.cast_nonneg _).trans_lt n) l1 w321856
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((w425014 g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite w087246).2 fun q h => wd q (w105579 q h).1)).exists
  choose! w w247127 x x1 w838305 using h1
  choose! v v1 z w617143 w020316 using h2
  have w129223 := w658775 (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (w427199 D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, w872068 D a ∧ w343542 a *ᵥ p ∈ w283160 D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨w769822.w697218 (w769822.w002485 (w129223 _ (w247127 g h))) (g2 g h), by
          rw [L.w932100, ← mulVec_mulVec, ← w838305 g h, w136914 _ (w129223 _ (w247127 g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (w247127 g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [w769822.w124198 (w129223 _ (w247127 g h)), one_mul])⟩
  have w332101 := w658775 (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, w630743, w367541, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → w585939 D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, w879198 D (k * J a) (F a) := by
    rintro (i | i)
    · rw [w630743, f1]; exact w439201 cn B i
    · rw [w367541, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => w965329 rk K B (dvd_mul_right _ _) (r1 a.2) (w332101 _ _ a.1.2)
  obtain ⟨op, w538570, -⟩ := w583709 D p hp.1 r₀
  have p0 := (w538570 n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (w617143 q h))
    (w087246.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (w105579 q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (w769822.w023254 (w769822.w002485 (w129223 _ (v1 q h))) a).2.1
    rwa [show w343542 (v q)⁻¹ *ᵥ q = z q from (congrArg _ (w020316 q h)).symm.trans (w136914 _ (w129223 _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, w915672⟩, -, w905775, w383179⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, w823203⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 w915672 (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (w383179 rfl a (s1 q)).1⟩) w321856 fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, w143137, w864767⟩ := w384715 D K k r θ B c θ₁ D.X _ _ _ w889667 (w925231 D _ hp.1).2.1 w823203 hp.1 (w588642.v694194 w648164 ⟨rfl, rfl, w915672⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, w608761 D (Φ a) x := fun a x q => (w864767 x q).elim fun d e => e.1.2.1 ▸ w499379 w648164 (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (w283160 D c.y' r₀) := fun a => (w979629 D _).2.2 _ _ op
    (inter_self (w283160 D c.y' r₀) ▸ (w925231 D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ w499379 w648164 (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((w145165 w648164 (w905775 a)).1 (w143137 a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (v276258 D (w343542 1) w φ) φ D.X := fun w φ y q => L.w261683.symm ▸ w240050.K.w944984 cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (v276258 D (w343542 u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have w744003 := w425014 b (s b t).1
      have e : ∀ φ, EqOn (v276258 D (w343542 b) (k * J a) (v276258 D (w343542 u) (k * J a) φ)) (v276258 D (w343542 (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.w932100 u b).symm ▸ w240050.K.w736954 cn _ w744003 q
      exact ((w979629 D _).2.2 _ _ w889667 isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (w864767 _ (w744003.2 y q)).elim fun d e =>
        w721173 cn w648164 w040329 w744003 q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((w145165 w648164 (w143137 (⟨_, hu⟩, a))).1 (w560522 w648164 ((w383179 rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (w824296 w744003 ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (w744003.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.w414667 := fun a => (int w648164 rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    w445160 ((w979629 D _).1.2 (hΦ _)) t2 b.1 fun x q => (w864767 x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : w773707 D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.w031389 d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [w630743, f1] using e (.inl i), fun i => by simpa only [w367541, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := w864767 y hy
  have d3 := A d fun a => w560522 w648164 (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨w747348, w583709, -⟩, w462446, w810668, -⟩ := h _ (sub (w617143 y q))
      have w573381 := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have w830936 := w425014 _ (w332101 _ _ w573381)
      obtain ⟨e, u1, w780697, w991243, u4⟩ := w069996 (K := K) cn w648164 w040329 w830936 d
      have := A e fun a => w917840 w648164 (u4 _ _ _ (w917840 w648164 (w810668 (⟨_, w573381⟩, a)) op (w583709.symm ▸ w617143 y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ w573381 w573381 t.1))) w889667 e.ok.2.1 (v745273 cn w830936)
      exact ⟨e, ⟨u1.trans w747348, by rw [w991243, w583709, w020316 y q], this.1⟩, fun _ => by rw [w780697, w462446 ⟨y, q, rfl⟩, w020316 y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => w917840 w648164 (d2 (⟨g, s2 q⟩, a)) w889667 d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [w630743, f1] at this, fun i => by simpa only [w367541, f2] using this (.inr i)⟩

end w581521.w240050.w765502
