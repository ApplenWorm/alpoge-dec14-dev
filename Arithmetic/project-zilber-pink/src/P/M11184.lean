import P.M35161
import P.M96244
import P.M41764
import P.M29557

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w284653
open w581521 Matrix Finset w060607 K K.P w581521.L w581521.LT.A
open w581521.Lie (w290982 w296332 w464435)
open w581521.Top (w559729)

theorem w218302 {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have w314287 : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k w314287.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem w006465 {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : w148367 n} {E : w559729} {A : w290879 r} {J : w295602 n ℝ} {θ : ℂ} {F G : Sc}
theorem w686601 (c : v721114 L (s.v836415 0)) {w v : w295602 n ℂ} (a : w734571 (s.v836415 j) w) (b : w734571 (s.v836415 j) v) : w734571 (s.v836415 (j + 10)) (X L w v) := fun k =>
  v132842 (up (v132842 (up (b k)) (w195599.w131807 c a b k))) (v665522 (w128281 (o153732 (c := 2) (v224196 (s.w774495 _)))) (w195599.w131807 c (fun i => up (a i)) (w195599.w131807 c a b) k))
section
variable (cm : w296332 E) (w507880 : θ ∈ E) (w742904 : star θ = θ) (w010263 : w123946 (s.v836415 0) θ)
include cm w507880 w742904 w010263
theorem v756376 (σ : w509195) {c : ℂ} (w879939 : c ∈ E) (cr : star c = c) (c0 : w123946 (s.v836415 j) c) : ∃ x ∈ E, star x = x ∧ w123946 (s.v836415 (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : w509195, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.v836415 (j + 2) + 1 := ⟨_, rfl⟩
  have w962180 : ∀ (z : ℂ) (t : ℝ), t = z → w123946 (s.v836415 (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := w891315.w085240 _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.v836415 (j + 2) := v224196 (s.w774495 _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.v836415 (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((v049081 (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.v512875 (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have w592729 := fun ρ => w580222 cm ρ w507880 w742904
  have rc := fun ρ : w509195 => w962180 _ _ (w580222 cm ρ w879939 cr) (up (w174985 ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := w218302 (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : w509195, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← w592729]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) w507880) (intCast_mem E a)), by simp [w742904],
    v665522 (up (o153732 (j := j + 3) (by nlinarith))) (w128281 (w582664 (v665522 (o153732 (j := j + 3) (by nlinarith)) (up w010263)) (up (w476996 (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (w962180 _ _ (w592729 σ) (up (w174985 σ.toRingHom w010263))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((w962180 (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, w592729, w592729]) (w582664 (up (w174985 ρ.toRingHom w010263))
      (up (w174985 σ.toRingHom w010263)))).2 (sub_ne_zero.2 d))
theorem v791119 (w321930 : ∀ σ ρ : w509195, σ θ = ρ θ → LT.A.v921748 E σ ρ) (c : v721114 L (s.v836415 0)) (w513829 : J ∈ w715738 L) (P : w290982 L J E A ⊤) (f : P.v359527)
    (h : ∀ i, w734571 (s.v836415 j) (P.e i) ∧ w734571 (s.v836415 j) (P.f i)) (σ₀ : w509195) (i : Fin r) : ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧
      (∀ k, w734571 (s.v836415 (j + 34)) (P'.e k) ∧ w734571 (s.v836415 (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.v921748 E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := w881442 P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.w085608 i)
  have c0 : w123946 (s.v836415 (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact v665522 (v512875 ((h i).1 k)) (w128281 ((h i).2 k))
  obtain ⟨x, x1, w838305, x0, w862646, w023185⟩ := v756376 cm w507880 w742904 w010263 σ₀ (t.w879939 i cm) (t.v054026 i) c0
  exact w138370 cm w513829 P f σ₀ i x1 w838305 w862646 (fun ρ p => w023185 ρ (mt (w321930 _ _) p)) h fun v u => ⟨fun k => up (u k),
    w686601 c (fun k => up (v665522 (v665522 (up c0) x0) (up ((h i).2 k)))) (w686601 c (fun k => v665522 (v665522 (up x0) (w128281 (w582664 w802905 (v665522 (up c0)
      (w877684 x0 (v224196 (s.w774495 _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : w961495 F G) (w537204 : w705646 F) (pj : w785210 F) : w042696 G := fun D E r A P R ⟨b, c, _⟩ cm sp w338389 μ w hμ => by
  classical
  obtain ⟨θ, w507880, w010263, -, w742904, w321930, T, w744651, T1, w074002⟩ := ((w537204 R E b sp.1).2.2.2.2 cm).2.2
  let g := w601798 h.1 b
  let s := v940888 0 (g.w774495 1)
  have sl : ∀ j, w812906 (g.v836415 j) D.L := fun j => ⟨g.w774495 j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ v202846 D.L D.y₀, ∃ P' : w290982 D.L y E A ⊤, P'.v359527 ∧
    (∀ i, w734571 (s.v836415 (34 * k)) (P'.e i) ∧ w734571 (s.v836415 (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : w290982 D.L y E A ⊤) (ν : w509195 → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (w321930 _ _ p).v224196 cm with k | k
    · rw [w390467 P' k, v σ m]
      exact neg_injective ((u σ (σ.trans w391106) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [w826265 P' k, v σ m, u σ ρ k]
  obtain ⟨k, w456038, w475049⟩ := w006465 (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, w223984, P', a, u, e⟩ =>
      ⟨y, w223984, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, w223984, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ w223984) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, w464435 A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.v921748 E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, w223984, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, w617143, P'', a', u', b', c'⟩ := v791119 (s := s) cm w507880 w742904 w010263 w321930 (sl 1).2 (connectedComponentIn_subset _ _ w223984) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := w475049 ⟨_, ⟨z, w932162 w223984 w617143, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => w826265 P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have w702372 : R ≤ s.v836415 (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, w338389, fun i => ⟨fun l => w758391 ((sp.2 i).1 l) w702372,
        fun l => w758391 ((sp.2 i).2 l) w702372⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (w074002 ρ k σ m (p θ w507880 w742904)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, w223984, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.v836415 (34 * k) ≤ g.v836415 3 := by
    have r1 : r ≤ g.v836415 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have w747348 : 65536 ≤ w857491 (g.v836415 1) := (g.w774495 1).trans (w962675 _)
    have w303567 : k ≤ w857491 (w857491 (g.v836415 1)) := w456038.trans (le_trans (by simp) (v049081 (a := 3) (by omega)
      ((v904578 (x := g.v836415 1) w744651 r1).trans (Nat.le_add_right _ _))))
    have w617143 := (w962675 (g.v836415 1)).trans (w962675 _)
    have w020316 := v904578 (a := 35) (le_trans (by omega) (w962675 (w857491 (g.v836415 1)))) le_rfl
    exact (w289634 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.v836415 1 + 34 * k ≤ _) (w020316.trans (g.v512875 1 3)))).trans
      ((v799560 h.1 (g.v836415 2)).trans (g.v639272 2).ge))
  have p : ∀ X, g.v836415 3 ≤ X → w467740 X P' := fun X o => ⟨v785579.up sp.1 (w702372.trans (l.trans o)), fun i =>
    ⟨fun t => w758391 ((u i).1 t) (l.trans o), fun t => w758391 ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, w223984, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => w758391
    ((pj D _ y E r A ⊤ P' (sl 3) w223984 cm (p _ le_rfl)).2.2.2 w889875 t) ((g.v639272 3).ge.trans (fin h b 4))⟩
end w399838.w424436.w284653
