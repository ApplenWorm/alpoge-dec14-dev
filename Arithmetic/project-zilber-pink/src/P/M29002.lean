import P.M11982
import P.M56581
import P.M03887
import P.M42346

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069 w581521.w704916 w060607 IsLocalRing
open w556393.w786757 (w842970 w748279)
open w692049 (w555103)
variable {R b : ℕ}

theorem w359083 {s : w933418.v088177} {l} {H : w555103 s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : w524132 R)
    (sz : Sc R H.L) (e : w353565 R 6 ≤ b) : ∃ 𝒬, C.w705984 b s H μ 𝒬 := by
  have σ := d.2.1
  have h := w794091 hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := w015186 H σ hR sz
  obtain ⟨c', c2, w499190⟩ := w806582 H σ hR sz
  obtain ⟨c'', w915672, -, w553964⟩ := v551462 _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := w809580 σ sz h
  have w575353 : R ≤ b := (w180749 6 R).trans e
  have w080042 : w353565 R 3 ≤ b := (w761155 (by omega) R).trans e
  have z : ∀ {x : ℤ}, w654880 R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans w575353)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (w494226 (le_max_left _ _) ok) g, fun μ =>
    ⟨w491314 ⊤ g, fun h => w499190 k (w494226 (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      w337903 w175995 w337615 w251945 v011509.w219002 w581521.w380013.w256058.w407524 H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans w575353, fun i j k => z (sz.c i j k)⟩,
    ((v289906 σ).trans sz.1).trans w575353, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans w080042, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 w080042)⟩⟩, ⟨S, fun δ u i j => w758391 (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [w654880, pow_one]; omega
  have un : ∀ c ≤ w534253 R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (w045266 h)).trans ((w761155 (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (w765902 h))).ne_zero
  have w : ∀ u : w427199 s.N k, Commute u (w454723 s k) ↔ w961310 H μ u := fun u => (w832701 h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (v011509.w035940 (un c c1))
  obtain ⟨g', g1, g2⟩ := v011509.w086024 (w723330 σ sz h le_rfl k (un _ (w301140 h (by omega)))).1.tow161820
    (w499190 k (v011509.w035940 (un c' (c2.trans (w301140 h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, w780697⟩ := w553964 (w095070 ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (v011509.w035940 (un c'' (w915672.trans (w301140 h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨w991243, u4⟩ := w491314 ⊤ u u1
  rw [mul_one, one_mul] at w780697
  exact ⟨u, ((sep u).1 w991243).1, (w u).2 u4, ((sep u).1 w991243).2, (congrArg (· * g) w780697.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem w691425 (o : w462100) (D : w063846) (hR : w524132 R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : w933418.v088177) (l : ℕ) (H : w555103 s.N l), ∃ ν 𝒬 E₀, C.w705984 b s H ν 𝒬 ∧ w439279 D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, w747348, ⟨f1, f2, w207706, w816711, w337210⟩, w583709⟩ := o D
  have h := w794091 hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := w102136 σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (v011509.v174850.v308409 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have w779923 : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.w779923 _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := w359083 (s := ⟨s.N, H'.L, s.w, w779923, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (w765902 h)) sz (((w369498.iterate 6 (w045266 h)).trans ((w356371 6 2).le.trans (w461592 hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, w779923, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, w747348, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, w842970.1 (((w842970.2 hm).v308409 i).mul (w842970.2 (d1 ▸ f2))),
    fun x => by rw [← w207706, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', w816711], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.v132842 D.y₀) 0 fun j r => (w337210 j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (w337210 j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.w046811 D.y₀) = w454723 s ℂ * (β' * E)
    rw [Matrix.mul_assoc, w583709, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w454723, w748279.2 fun a j z => by rw [t a j z]]

end w399838.w476069
