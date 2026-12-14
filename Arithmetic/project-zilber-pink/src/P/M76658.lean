import P.M70831
import P.M94434
import P.M33808

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w463310.w862732
open Matrix w581521 w581521.w063846 MvPolynomial w399838.K
variable {D : w063846} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem w182280 {c : w240050.w151962 D} (h : v999912.w239167 D c a) (l : a ≤ b) : v999912.w239167 D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.w283160 y u).1.trans l', fun v w => (h.w283160 y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (w276988.w338283 (b := a) (y := y)) (w276988.w530454 l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : w295602 D.n ℝ → Fin r → ℂ} (h : w240050.w053045 M k η) : v568754.w654877 D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  w632733.K.w212795 (w632733.K.w001615 (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem w066042 (D : w063846) : w271790 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.v804134 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [w343542, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem w120576 {S : w911996} (nm : w451509 F S) (h : w224615 D R) (l : v080436 M R) (l' : v080436 M' R) : w671894 (F R) (w547025 D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have w588463 : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.w779923 D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using w060607.w511838 (K := ℚ) (c := 1) (by simpa using w588463) w588463, w060607.w031921 w588463]) (fun _ => w060607.w031921 w588463) (w066042 D)
  simpa only [w343542, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem w150057 (B : w524132 R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : w671894 a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    w671894 (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : w219439 (w975141 B) a 0 := ⟨l⟩
  have : w219439 (w975141 B) r 0 := ⟨u⟩
  have : w219439 (w975141 B) r' 0 := ⟨u'⟩
  have d := (w673381.v376620 (s := w975141 B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).v694194 fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem w446254 (F : ℕ → ℕ) (S : w911996) : w851091 F S := fun zp w344057 g nm wr ge w293067 nu w222759 w707046 lo D M R h w234606 => by
  obtain ⟨-, c, hB, w320304⟩ := ge D R _ h le_rfl
  have w166225 : ∀ x, w524132 x → v080436 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have w074350 := nm.nm D 3 R h (w166225 R h.1)
  have w830720 := nm.nm D M R h w234606
  obtain ⟨k, w456038, bs⟩ := w074350.bs
  have r1 := J.v124077 g R
  have r2 := J.v124077 g (F R)
  have h1 := w276988.w899648 h r1
  have B := (w276988.w899648 h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (w166225 _ h1.1) c.tow122178 k w456038 bs
  have w603763 : ∀ J, ∀ x, F (F R) ≤ x → v071449 x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((w693945.ad h1.1 (w693945.v665522 h1.1 (w693945.v381367 w456038) (w693945.ad h1.1
    (w693945.v381367 ((w880545 c.tow122178).trans h1.2.1.1)) (w693945.w220534 h1.1 (by decide)))) (w693945.w220534 h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => w060607.w758391 ((hQ J).2.1 m) u⟩
  have t1 := w344057 D _ c.tow122178 _ _ k t Q h1.1 r2 (w074350.r.trans r2) (w456038.trans r2) w320304.sz.1 hB w074350.sc (w707046 D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨w603763 J _ le_rfl, (hQ J).2.2 _ w964983.P.w350410⟩
  obtain ⟨ζ, N, z, w314287, w966260, w277309, pt⟩ := zp _ (w693945.w641148 (j := 9) B)
  have pa := pt _ _ (w150057 B (w120576 nm h (w166225 R h.1) w234606) r2 (w074350.r.trans r2) (w830720.r.trans r2))
  rw [w693945.w400815] at z w966260 w277309 pa
  have L : A 12 (F (F R)) ≤ w733626 F R := w276988.w283641 g R (i := 2) (k := 99)
  have w080042 : F R ≤ A 12 (F (F R)) := w693945.v381367 r2
  have w582664 := w276988.w899648 h1 w080042
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  refine ⟨c, ζ, w060607.w758391 z ((w693945.w743159 (by decide)).trans L), _, L, ⟨w582664.1, w582664.2.1, ⟨w234606.1, w234606.2.1, w234606.2.2.trans (r1.trans w080042)⟩, w074350.r.trans w080042,
    w830720.r.trans w080042, w182280 w320304 w080042⟩, ⟨k, w456038.trans w080042, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, w338266 (w277309 _ _ (w603763 J _ (w693945.v381367 le_rfl))) (w693945.w743159 (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h w080042, w222759 D R _ h w080042⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w693945.v665522 B (w693945.w743159 (j := 6) (by decide)) w966260)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 w314287.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((w293067 D R h).2.2 M w234606.1 w234606.2.2).2 γ ((show D.w499190 3 ≤ D.w499190 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, w276988.w410405 p w080042, q⟩

end w399838.w463310.w862732
