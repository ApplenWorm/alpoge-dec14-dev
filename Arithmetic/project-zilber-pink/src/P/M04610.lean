import P.M72728
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix Finset w753068 w508236
open L (w954675 w605519 w758509 w198395)
open LinearMap (range)
variable {n n' : ℕ} {L : w148367 n} (L' : w148367 n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (w295602 n K)} (R : w288919 L T)
  (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : w295602 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : w997872 L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem w289510 [w399838.T.Sc] (w770129 : w374916) (w902116 : w581521.w608183.T.w641763) (fa : w581521.w608183.T.w350316) (un : w581521.w608183.T.w981869) (w217802 : w581521.w608183.T.w643235) : w581521.w608183.T.w703898 := by
  intro n n'
  obtain ⟨c₀, w902116⟩ := w902116 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, w902116⟩ := w902116 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, w217802⟩ := w217802 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨w277002, d, ok⟩ := w747348 pd.ok.1
  replace ok := ok C₃
  have w490702 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ w277002 C₃.succ_ne_zero
  have w932599 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ w277002 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have w971503 := w277002.trans w490702
  have w857491 : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ w971503
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have w053045 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ w971503).trans_lt w053045).le
  obtain ⟨k, kl, gp⟩ := w938749 (Sum.elim (fun k => v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k)) fun k => v558972 v (ψ *ᵥ R'.z k) / v558972 v (R'.z k)) s1
  have w831177 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := w508236.card R; have := w508236.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have w763186 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace w053045 := w053045.trans_le w763186
  have w175482 : B < S := (le_self_pow₀ w971503 (by omega)).trans_lt w053045
  have S1 := w971503.trans_lt w175482
  have w942729 := pd.w603763.1.1
  have G : ∀ T T' (R : w288919 L T) (R' : w288919 L T'), w544874 L' R v R' c b e e' ψ → (∀ k, S < v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k) →
      S ^ 3 ≤ v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k)) → w997872 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (w770129 n n' L L' K T R e e' ψ d (w747348 pd.ok.2).2.1 pd.w603763.1 pd.w603763.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.w892023 v e φ (b ^ C₃) → R.w892023 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans w932599, fun s t r p q => w502688 (a.2 s t r p q) (by gcongr)⟩
    have := w902116 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨w942729, pd.w603763.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.w603763.1.2.2.1, pd.w603763.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => w502688 (pd.w236842.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => w277820 (pd.w236842.2.2.1 k) w490702⟩, ⟨w971503, w175482, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (w285094 (R.w314679 k).1)).1 (gp k ((lt_div_iff₀ (w285094 (R.w314679 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (w421579.w265827 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.w603763.1, pd.w603763.2.2, pd.w603763.2.1⟩, pd.w236842.1, pd.w236842.2.1, pd.w236842.2.2.2.1, pd.w236842.2.2.1, pd.w236842.2.2.2.2.2,
    pd.w236842.2.2.2.2.1⟩ fun k => gp (.inr k)
  have w276667 : w873665 L c (w141433 v R ψ S) := w421579.w767015 v703851 (by omega)
  have la := w502688 ((w902116 L L' K T T' R R' v b e e' ψ pd).2.2 _ w592850 w276667) w932599
  have la' := w502688 la (le_self_pow₀ w971503 (Nat.succ_ne_zero 1))
  replace w217802 := (w217802 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (w575652 w942729).2 (w059037 w942729 ((w575652 w942729).1 p) ((w575652 w942729).1 q))
  have w828161 := (w575652 w942729).2 h.v751435
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have w810203 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (w857491 (by omega)).trans w053045.le
  have w383021 := (un n L K v _ ((w747348 ok).2.2 1) _ _ S⁻¹ w276667 la' sub w828161 (by positivity) (r1.le.trans (one_le_pow₀ w971503))).2
  have w851666 := (un n L K v _ ((w747348 ok).2.2 1) _ _ _ (w915675 w276667) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem w828161)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} w276667 la sub w828161 (sq_nonneg _) (w810203.trans_lt r1) rfl
  clear w902116 un G gp w770129
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (w831177.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, w265173 L v c (range e.mulVecLin) (w141433 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → v080436 v s y → v080436 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((w277820 (w383021 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((w857491 (by omega)).trans w053045.le))
      (by positivity))).add w770000).v821038 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → v080436 v s y →
      v080436 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ w598796 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ v080436 v B (u.1 *ᵥ w141433 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, v080436 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ w141433 v R ψ S - a') ⬝ᵥ w825663 L K *ᵥ y = 0) →
        ∃ u u', w265173 L v c (range e.mulVecLin) (w141433 v R ψ S) S⁻¹ u ∧ w265173 L v c (range e.mulVecLin) (-w141433 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ w141433 v R ψ S := fun Q a1 a2 a3 w560602 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.w305471 a1 a3).1, w560602⟩
    replace p := w018338 p w810203
    have p' := (w383021 u p).2.2.1
    have t : u ∈ w598796 L (range e.mulVecLin) := ⟨w217802 (w383021 u p).1, fun y m => (w383021 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (w383021 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : w141433 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem w828161 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := w851666 _ ⟨m', h.w749805 d m' fun x o => by
      rw [← w835748 t.1, mulVec_sub, w554971]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (w548899 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, w018338 p' ?_, by rw [v665522, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, w554971]⟩
    rw [← pow_mul, ← pow_add]
    exact w857491 ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear w383021 w851666 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.v918797 m)
  refine ⟨w141433 v R ψ S, S⁻¹, ⟨w592850, fun z => ((h.w524161.2 β (h.w524161.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((w691979 β).symm.trans (by
    rw [z, map_zero]))), h.v751435, w276667, fun σ i _ => w670872 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 w763186 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ w971503)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (w389049 w942729 a).2) (fun y m s => h'.low (h'.v918797 m))
      (h'.w305471 inf_le_left lw).2
    have w371077 : u.1 *ᵥ w141433 v R ψ S ∈ range e.mulVecLin := t.2.1 _ w828161
    have := h'.w504903 w371077 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (w421579.w306240.1 t.1).1.w059037]
      exact (w835748 t.1 _ _).trans ((h.v745273 m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem w371077 this.1) (w992891 h'.w902116.2.2.2 w971503 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have w769639 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (w575652 w942729).2 (by
    rw [mulVec_mulVec, w421579.w524466.1 (is.1 m).2, ← mulVec_mulVec, (w575652 w942729).1 p])
  have w139606 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact w769639 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (w389049 w942729 a).2 y a', (w421579.w306240.1 w139606).1.w059037 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (w136914 g y ▸ (w202291 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (w136914 g)) _).finrank_eq.le
  refine f _ (w769639 g o _ w828161) (w202291 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [v665522, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, w136914]
  rw [mulVecLin_apply, sub_dotProduct, w835748 w139606, ← w554971 u (g.1 *ᵥ y), w835748 t.1, ← v665522, sub_eq_zero]
  exact (h.v745273 m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨w139606, w769639 g o, w769639 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) w139606, c u g q.ge, c g u q.le⟩
end w581521.w608183.v441415
