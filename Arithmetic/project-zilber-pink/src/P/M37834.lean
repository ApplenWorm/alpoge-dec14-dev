import P.M74158
import P.M38972
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex Asymptotics w581521.Z.v080436
open w692049 (v166931 w962158 w277309 v558972)
open W (Le v413262 w039537)
open E (w870640)
open w581521.w234091 (w917721 w125699 w608540 w587449 w641549)
variable {D : w063846} (C : D.v410370) {σ : ℂ ≃+* ℂ} {x y : w295602 D.n ℝ}

theorem w538610 {k : w870640} (h : C.w231743 k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.w180751 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((w462446 C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((w462446 C).sep x q.2.1 y h.1).1 (w416847 ((w949594 q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (w217535 q a b))
  have := ((w234091.v674970 D (w234091.w964141 C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem w700363 {N u u₀ x'} (p : 0 < N) (h : C.w202300 σ u N x' x) (m : C.w180751 σ x x u₀) :
    ∃ γ ∈ D.w499190 3, x' = v089970 γ x ∧ w217210 N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := w587449 (w641549 (i N p)) (w608540 (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, w917721 (w125699 (w587449 c (q N p))) this⟩
theorem v952775 {ρ m E n w B d s Y : ℝ} {a b : ℕ} (w873201 : 0 < ρ) (w465394 : 0 < E) (n0 : 0 ≤ n) (w579066 : 0 ≤ w) (w858269 : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (w916073 : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have w590009 : 1 ≤ Y := one_le_two.trans w916073
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ w465394] at h
    exact h.trans_eq (by ring)) w873201
  have a1 := one_le_pow₀ (n := a + b) w590009
  have a2 := one_le_pow₀ (n := b) w590009
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right w858269, le_mul_of_one_le_right w858269 a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem w371959 (S : w911996) : w610965 S := by
  intro pf w163234 w945489 w902666 cls w754151 w407437 D cr
  obtain ⟨c, hc⟩ := w407437 D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv w899098 w761905 ho hX w858269 st h o w641148 => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc w899098 w761905 ho st h o
  obtain ⟨w314287, w447294, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (w462446 C).full
  have w589363 : ∀ i, D.w387038 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(w462446 C).w499379 i, fun γ g => (w624951.P.w854350 wt i).2 γ (w234091.w912113 w447294 g)⟩
  obtain ⟨r, w575353, w391106⟩ := w945489 D C N k₀ w314287 w447294 wt
  obtain ⟨e, f, e0, w357546, hf⟩ := w902666 D _ (C.θ 3) N k₀ w n B ψ w589363 h r w575353
  obtain ⟨cl, s, s1, s2, w624511⟩ := cls D p E N v.hp.1 cp
  have nz := (w462446 C).model.ne
  have w125775 : ∀ g ∈ w056596 D p E N, w039537 g y ∈ D.X := fun g q => q.1.2 y w761905.1
  have ac : ∀ (γ : w473129 D.n) g, w039537 (w277309 γ.1 * g) y = v089970 γ (w039537 g y) := fun γ g => (w873907 (w430843 γ) g y).trans (w442933 γ _)
  obtain ⟨-, j, -, w926895, -⟩ := st 0 0 0 ⟨(w964983.P.w902096 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have w465394 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le w926895)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w214124 := ho.1
  have := pf p v k _ _ s (fun g => f (w039537 g y)) (fun g => C.θ 3 (w039537 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) w761905.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (w125775 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (v952775 (ρ := r * e) (by positivity) w465394 n.cast_nonneg w.cast_nonneg w858269 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ w465394.le (by linarith) _))) ?_).not_gt w641148
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (w125775 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (w234091.w912113 w447294 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y w761905.1 X g _ w214124 ⟨nz y w761905.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.w249835.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := w538610 C w761905 hσ
  obtain ⟨u₀, w858191⟩ := w538610 C w899098 hσ
  have w209388 := hσ _ w761905.2.2.1
  obtain ⟨f', w605472, hf'⟩ := w391106 σ y y u _ _ f w209388 mu w357546 fun x q => (hf x q).1
  generalize r * (e * n * w) = K at w357546 w605472 hf hf' ⊢
  obtain ⟨x', w093127⟩ := w069986 C w314287 w447294 mu x w899098.1
  obtain ⟨γ, g, rfl, cg⟩ := w700363 C w314287 w093127 w858191
  obtain ⟨v', w998745, w321856⟩ := w093127
  obtain ⟨α, j, a1, a2, a3, w560602, l⟩ := st K _ f' ⟨w605472.1, fun x q => by
      obtain ⟨x₁, w093127⟩ := w069986 C w314287 w447294 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ w093127
      exact w854173 v ((congrArg₂ (Le _ K) t2 t1).mpr (w196144 (w280878 (hf _ (C.wf _ _ _ _ w093127.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [w605472.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.w856118.w367788 w589363 a q))]; rfl⟩
    (w163234 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      w314287 w447294 w209388 w998745 (fun i => by cases i; exacts [⟨w357546, w605472⟩, ⟨w638585 (w589363 _) K, w638585 (w589363 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, w917721 b w321856⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (w308752 g w899098.1)).2.2 m fun δ a => by
        rw [← w964983.P.w963817]
        refine o _ (mul_mem (w234091.w912113 w447294 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, w858191⟩ (w917721 (w587449 w608540 ?_) cg)
        simpa using w587449 (w751940 a) (w608540 (A := γ.1))))
  obtain ⟨g', q, w093127⟩ := w754151 D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, w560602⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := w624511 g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ w093127
  have n1 := nz _ (w125775 _ q)
  rw [ac, Z.w856118.w367788 w589363 a (w125775 _ (s2 q₀))] at t1 n1
  rw [ac, w357546.2 δ a _ (w125775 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end w581521.w612598.Q
