import P.M18356
import P.M42107
import P.M25698

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 v458770 v229546 w911996)
variable {g r : ℕ}

def pp : v574918 (g + r) →ₗ[ℤ] v574918 g := LinearMap.funLeft ℤ ℤ fun i => w694113 g r (.inl i)
def v663616 : v574918 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => w694113 g r (.inr (.inl j))
def wt : v574918 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => w694113 g r (.inr (.inr j))
def w784294 (g : ℕ) (w : Fin r → ℤ) : v574918 (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (w694113 g r).symm
lemma w292313 {x y : v574918 (g + r)} (h1 : pp x = pp y) (h2 : v663616 x = v663616 y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (w694113 g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma w542247 (a : v574918 g) : pp (v504839 a : v574918 (g + r)) = a := by ext i; simp [pp, v504839]
@[simp] lemma w468819 (a : v574918 g) : v663616 (v504839 a : v574918 (g + r)) = 0 := by ext i; simp [v663616, v504839]
@[simp] lemma w642741 (a : v574918 g) : wt (v504839 a : v574918 (g + r)) = 0 := by ext i; simp [wt, v504839]
@[simp] lemma w711674 (w : Fin r → ℤ) : pp (w784294 g w) = 0 := by ext i; simp [pp, w784294]
@[simp] lemma w395849 (w : Fin r → ℤ) : v663616 (w784294 g w) = 0 := by ext i; simp [v663616, w784294]
@[simp] lemma w832776 (w : Fin r → ℤ) : wt (w784294 g w) = w := by ext i; simp [wt, w784294]
lemma w161786 (j : Fin r) : low ℤ g j = Pi.single (w694113 g r (.inr (.inl j))) 1 := rfl
@[simp] lemma w361567 (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, w161786]
@[simp] lemma w765333 (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, w161786]
@[simp] lemma w057402 (j : Fin r) : v663616 (low ℤ g j) = Pi.single j 1 := by ext i; simp [v663616, w161786, Pi.single_apply]
lemma w846032 (a b : v574918 g) : (v504839 (a + b) : v574918 (g + r)) = v504839 a + v504839 b := w292313 (by simp) (by simp) (by simp)
lemma w995970 (a b : v574918 g) : (v504839 (a - b) : v574918 (g + r)) = v504839 a - v504839 b := w292313 (by simp) (by simp) (by simp)
lemma w246916 (a : v574918 g) : (v504839 (-a) : v574918 (g + r)) = -v504839 a := w292313 (by simp) (by simp) (by simp)
lemma w009283 : (v504839 0 : v574918 (g + r)) = 0 := w292313 (by simp) (by simp) (by simp)
lemma w099160 (k : ℤ) (a : v574918 g) : (v504839 (k • a) : v574918 (g + r)) = k • v504839 a :=
  w292313 (by rw [map_smul, w542247, w542247]) (by rw [map_smul, w468819, w468819, smul_zero])
    (by rw [map_smul, w642741, w642741, smul_zero])
lemma w085235 (x y : v574918 (g + r)) : v657442 x y = v657442 (pp x) (pp y) + (wt x ⬝ᵥ v663616 y - v663616 x ⬝ᵥ wt y) := by
  rw [w460078, w460078, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma w188940 (a : v574918 g) (y : v574918 (g + r)) : v657442 (v504839 a) y = v657442 a (pp y) := by simp [w085235]
lemma w727366 (a : v574918 g) (y : v574918 (g + r)) : v657442 y (v504839 a) = v657442 (pp y) a := by simp [w085235]

structure w943200 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : v574918 (g + r) → F) : Prop where
  pure : w911996 h ζ fun a => u (v504839 a)
  even : ∀ a, u (-a) = u a
  w443008 : ∀ a n, u (a + (2 * h) • v504839 n) = ζ (4 * h ^ 2 * v458770 n + 2 * h * v657442 (v504839 n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (v657442 d a) * u a
  w404077 : ∃ s : (w613553 g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : w613553 g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * v657442 y (v504839 (v229546 e))) *
      (u (a + y + h • v504839 (v229546 e)) * u (b + y + h • v504839 (v229546 e)) * u (c + y + h • v504839 (v229546 e)) * u (d + y + h • v504839 (v229546 e)))
def w534867 {F : Type} [CommRing F] (h : ℤ) (u : v574918 (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • v504839 e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : v574918 (g + r) → F}
lemma w145191 (S : w322632 h ζ u) : w943200 h ζ u := by
  refine ⟨S.pure, S.even, S.w443008, fun a d h1 h2 => ?_, 0, by simpa using S.w404077⟩
  have z : ∀ x y : v574918 (g + r), pp x = 0 → wt x = 0 → wt y = 0 → v657442 x y = 0 := fun x y a b c => by simp [w085235, a, b, c]
  let H : AddSubgroup (v574918 (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (v657442 d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, w838305, w862646⟩ ⟨w223984, y2, w501625⟩
        refine ⟨by simp [x1, w223984], by simp [w838305, y2], fun a => ?_⟩
        rw [← add_assoc, w501625, w862646, w142327, z y x w223984 y2 w838305, add_zero, w549792, S.pure.w647501]; ring
      neg_mem' := by
        rintro x ⟨x1, w838305, w862646⟩
        refine ⟨by simp [x1], by simp [w838305], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, w862646, S.even, w985117, w544189] }
  have e : d = ∑ j, v663616 d j • low ℤ g j := w292313
    (by simp only [map_sum, map_smul, w361567, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, w057402]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, w765333, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨w361567 j, w765333 j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma w943200.v233583 (S : w943200 h ζ u) (a : v574918 (g + r)) {d : v574918 (g + r)} (n : v574918 g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (v657442 d a) * u a := by
  have e : a + d = a + (d - (4 * h) • v504839 n) + (2 * h) • v504839 ((2 : ℤ) • n) := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
  have p : pp (d - (4 * h) • v504839 n) = 0 := by rw [map_sub, map_smul, w542247, h1, sub_self]
  rw [e, S.w443008, S.low _ _ p (by rw [map_sub, map_smul, w642741, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.w647501,
    w988095, w142327, w188940 _ (_ - _), p]
  congr 1
  refine w889756 S.pure (2 * v458770 n) ?_
  simp only [w099160, w196417, w404260, w114438]; ring
lemma w943200.map {F' : Type} [CommRing F'] (S : w943200 h ζ u) (f : F →+* F') : w943200 h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨w779218 S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.w443008, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.w404077.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma w943200.v663963 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : w943200 h (fun n => f (ζ n)) fun a => f (u a)) : w943200 h ζ u :=
  ⟨w826934 f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.w443008 a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.w404077.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma w943200.smul (S : w943200 h ζ u) (κ : F) : w943200 h ζ fun a => κ * u a :=
  ⟨w457717 S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.w443008]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.w404077.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma w534867.v451400 (H : w534867 h u) : w810138.w527224.w070671 h fun a => u (v504839 a) := fun a => (H (v504839 a)).imp fun m hm => by
  simpa only [w846032, w099160] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure w193074 (h : ℤ) (φ ψ : v574918 (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  w404077 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : v574918 g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • v504839 m) * φ (b + y + h • v504839 m) * φ (c + y + h • v504839 m) * φ (d + y + h • v504839 m)
  le : ∀ a m, φ (a + h • v504839 m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • v504839 m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : v574918 (g + r) → Γ}
lemma w193074.w389279 (T : w193074 h φ ψ) (a b : v574918 (g + r)) (m : v574918 g) (e : b = a + h • v504839 m) : φ b ≤ ψ a := e ▸ T.le a m
lemma w193074.w872992 (T : w193074 h φ ψ) (a b : v574918 (g + r)) (m : v574918 g) (e : b = -(a + h • v504839 m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma w193074.w443008 (T : w193074 h φ ψ) (a : v574918 (g + r)) (n : v574918 g) : ψ (a + h • v504839 n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • v504839 n)
    rw [← hm]; exact T.w389279 _ _ (n + m) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.w389279 _ _ (m - n) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
lemma w193074.v480196 (T : w193074 h φ ψ) (a : v574918 (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.w872992 _ _ (-m) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma w193074.congr (T : w193074 h φ ψ) {a b : v574918 (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.w389279 _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma w193074.w730724 (T : w193074 (2 * l) φ ψ) (X Y : v574918 (g + r)) (s : v574918 g) :
    (ψ (X + l • v504839 s) * ψ (Y + l • v504839 s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • v504839 s)
  obtain ⟨w570428, h2⟩ := T.ex (Y + l • v504839 s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • v504839 s + (2 * l) • v504839 n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • v504839 s + (2 * l) • v504839 w570428 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.w404077 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.w389279 0 (p + -p + (2 * l) • v504839 m) m (by module)
  have e2 := T.w872992 (X - Y) (q + -p + (2 * l) • v504839 m) (n1 - w570428 - m) (by rw [hp, hq]; (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  have w694113 := T.w872992 (X + Y) (-q + -p + (2 * l) • v504839 m) (s + n1 + w570428 - m) (by rw [hp, hq]; (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  calc _ = ψ (X + l • v504839 s) * ψ (X + l • v504839 s) * ψ (Y + l • v504839 s) * ψ (Y + l • v504839 s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   w694113
    _ = _ := by ac_rfl
lemma w193074.w150603 (T : w193074 (2 * l) φ ψ) (X Y : v574918 (g + r)) :
    ∃ s : v574918 g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • v504839 s) * ψ (Y + l • v504839 s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨w066881, h2⟩ := T.ex (X - Y)
  obtain ⟨w894543, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + w066881 + (2 : ℤ) • w894543 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.w404077 (X + Y + (2 * l) • v504839 m1) (X - Y + (2 * l) • v504839 w066881) (0 + (2 * l) • v504839 w894543)
    (0 + (2 * l) • v504839 w894543) (-X - l • v504839 s) (by rw [hs]; (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.w730724 X Y s)⟩
  have e1 := T.w389279 (Y + l • v504839 s) (X + Y + (2 * l) • v504839 m1 + (-X - l • v504839 s) + (2 * l) • v504839 m) (m1 + m - s) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  have e2 := T.w872992 (Y + l • v504839 s) (X - Y + (2 * l) • v504839 w066881 + (-X - l • v504839 s) + (2 * l) • v504839 m) (-w066881 - m) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  have w694113 := T.w872992 (X + l • v504839 s) (0 + (2 * l) • v504839 w894543 + (-X - l • v504839 s) + (2 * l) • v504839 m) (-w894543 - m) (by (try simp only [w846032, w995970, w246916, w099160, w009283]); module)
  calc _ ≤ ψ (Y + l • v504839 s) * ψ (Y + l • v504839 s) * ψ (X + l • v504839 s) * ψ (X + l • v504839 s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) w694113) w694113
    _ = _ := by rw [sq]; ac_rfl

lemma w193074.v814383 (T : w193074 (2 * l) φ ψ) (hl : Odd l) (w702372 : 0 < l) (q : v574918 (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • v504839 c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • v504839 c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (v504839 a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : v574918 (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [w009283] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := w920518 (fun a : v574918 g × Set.Icc (-l) l => Additive.ofMul (p (v504839 a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => w398329 (fun a => Additive.ofMul (p (v504839 a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : v504839 (a + (2 * l) • n) + μ.1 • q = v504839 a + μ.1 • q + (2 * l) • v504839 n := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
        simp only [p, this, T.w443008]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, w570428, w074350, w809400, w888237, w539055⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • v504839 a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.w150603 ((l - k) • v504839 a + (ν + δ) • q) ((-k) • v504839 a + ν • q)
      have e1 : (l - k) • v504839 a + (ν + δ) • q + ((-k) • v504839 a + ν • q) = v504839 a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • v504839 a + (ν + δ) • q - ((-k) • v504839 a + ν • q) = l • v504839 a + δ • q := by module
      have w694113 : (l - k) • v504839 a + (ν + δ) • q + l • v504839 s = v504839 ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
      have w033666 : (-k) • v504839 a + ν • q + l • v504839 s = v504839 ((-k) • a + l • s) + ν • q := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
      rw [e1, e2, w694113, w033666] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, w809400, w888237⟩, ⟨(-k) • a + l • s, ν, w570428, w074350⟩, ?_⟩
      have : p (v504839 a + μ • q) * p (l • v504839 a + δ • q) * p 0 * p 0 =
          (p (v504839 ((l - k) • a + l • s) + (ν + δ) • q) * p (v504839 ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [w539055, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (v504839 a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (v504839 a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma w193074.shift (T : w193074 (2 * l) φ ψ) (w702372 : l ≠ 0) (G : ∀ a, ψ (v504839 a) = 1) (P : v574918 (g + r)) (a : v574918 g) :
    ψ (P + v504839 a) = ψ P := by
  have z : ψ 0 = 1 := w009283 (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := w372730 (fun a => ψ (P + v504839 a)) (N := 2 * l) (by omega) fun a n => by
    rw [w846032, w099160, ← add_assoc, T.w443008]
  have k : ∀ a, ψ (P + v504839 a) = ψ (P + v504839 b) := fun a => by
    have := T.w730724 (P + v504839 b) (v504839 (a - b)) 0
    rw [w009283, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + v504839 b + v504839 (a - b) = P + v504839 a by (try simp only [w846032, w995970, w246916, w099160, w009283]); module, show P + v504839 b - v504839 (a - b) = P + v504839 (b - (a - b)) by (try simp only [w846032, w995970, w246916, w099160, w009283]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, w009283, add_zero]
lemma w193074.w987732 (T : w193074 (2 * l) φ ψ) (w702372 : l ≠ 0) (G : ∀ a, ψ (v504839 a) = 1) {a b : v574918 (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift w702372 G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma w193074.w814766 (T : w193074 (2 * l) φ ψ) (w702372 : l ≠ 0) (G : ∀ a, ψ (v504839 a) = 1) : w553413 (fun a => w553964 (ψ a)) 0 := by
  have z : ψ 0 = 1 := w009283 (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, w553964 (ψ (P + Q)) + w553964 (ψ (P - Q)) = w553964 (ψ P) + w553964 (ψ P) + w553964 (ψ Q) + w553964 (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.w150603 P Q
    rw [← w099160, T.shift w702372 G, T.shift w702372 G, z, mul_one, mul_one] at hs
    rw [← w309752 (T.ne _) (T.ne _), hs, w814998 (mul_ne_zero (T.ne _) (T.ne _)), w309752 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.v480196], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma w193074.pow (T : w193074 (2 * l) φ ψ) (w702372 : l ≠ 0) (G : ∀ a, ψ (v504839 a) = 1) (P : v574918 (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← w459166 (T.ne _) n0, w814998 (T.ne P)]; simpa using (T.w814766 w702372 G).mul P n
  · rw [← w459166 n0 (T.ne _), w814998 (T.ne P)]; simpa using (T.w814766 w702372 G).v480196.mul P n
def w569478 (o : w570889 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma w742841 (o : w570889 r) (j : Fin r) : (w569478 o j : ℚ) = v821038 o j := by
  rcases o with _ | p <;> simp [w569478, v821038]
lemma w591638 (i : Fin r) : ∃ o, w569478 o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [w569478, Pi.single_apply]⟩
lemma w280999 {i i' : Fin r} (h : i ≠ i') : ∃ o, w569478 o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [w569478, Pi.single_apply]
lemma w193074.all (T : w193074 (2 * l) φ ψ) (w702372 : l ≠ 0) (G : ∀ a, ψ (v504839 a) = 1) (G' : ∀ o, ψ (w784294 g (w569478 o)) = 1)
    (a : v574918 (g + r)) : ψ a = 1 := by
  have Q := T.w814766 w702372 G
  have h1 : ∀ i, w553964 (ψ (w784294 g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := w591638 i; rw [← e, G', w094607]
  have h2 : ∀ i i', i ≠ i' → w553964 (ψ (w784294 g (Pi.single i 1) + w784294 g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := w280999 c
    rw [T.w987732 w702372 G (b := w784294 g (w569478 o)) (by simp [e]), G', w094607]
  rw [T.w987732 w702372 G (b := ∑ i, wt a i • w784294 g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, w832776]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← w459166 (T.ne _) one_ne_zero, w094607]
    simpa only [add_zero, smul_zero] using Q.v078602 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← w459166 one_ne_zero (T.ne _), w094607, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.v480196.v078602 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : v574918 (g + r) → F}
lemma w943200.v401834 (S : w943200 h ζ u) (H : w534867 h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, w193074 h (fun a => v (u a)) ψ := by
  have z := w522322 v S.pure h0
  choose m hm using fun a => w372730 (fun m => v (u (a + h • v504839 m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • v504839 (m + (2 : ℤ) • n) = a + h • v504839 m + (2 * h) • v504839 n := by (try simp only [w846032, w995970, w246916, w099160, w009283]); module
    rw [this, S.w443008, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • v504839 (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : w613553 g → Fin 2 => v (u (a + y + h • v504839 (v229546 m))) *
      v (u (b + y + h • v504839 (v229546 m))) * v (u (c + y + h • v504839 (v229546 m))) * v (u (d + y + h • v504839 (v229546 m)))
    refine ⟨v229546 m, ?_⟩
    have := congrArg v (S.w404077.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end w228282.w557246
