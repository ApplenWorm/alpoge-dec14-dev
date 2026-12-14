import P.M29272
import P.M57893
import P.M86483

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Matrix Complex Filter Topology Metric
open w581521.N (v298013 w165337 w781405)
open w581521.N.w019269 (w165106)
open w581521.w964983.P (w350410 w611667)
open w581521.L (w656176 w619373 w283727 w490301)
variable {D : w063846} {γ : w473129 D.n}

theorem w240270 (γ δ : w473129 D.n) (x : w295602 D.n ℝ) : v089970 γ (v089970 δ x) = v089970 (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (w283727 γ δ).symm)
theorem w087407 (x : w295602 D.n ℝ) : v089970 1 x = x := (congrArg (· *ᵥ x) L.w533388).trans (one_mulVec x)
theorem w285406 (h : w323984 D.L D.y₀ γ) {x : w295602 D.n ℝ} (hx : x ∈ D.X) : v089970 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem w275632 (h : w323984 D.L D.y₀ γ) (Z : w295602 D.n ℂ) : D.e2 (v930430 D γ *ᵥ Z) * v930430 D γ = v930430 D γ * D.e2 Z := by
  have e : ad D.L ℂ (v930430 D γ *ᵥ Z) * v930430 D γ = v930430 D γ * ad D.L ℂ Z := ((w611667 h).1.2 Z).symm
  rw [w063846.e2, w063846.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem w469468 (R : Type) [CommRing R] (γ : w473129 D.n) {m : ℕ} (N : Fin m → w295602 D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = w656176 R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem w996399 (w109143 : w781405) (h : w323984 D.L D.y₀ γ) (a : D.w498032) (z : Fin a.m → ℂ) {x y : w295602 D.n ℝ} (hx : x ∈ D.X)
    (t : D.w062698 (a.w366591 z) x y) : v298013 D (D.e2 (v930430 D γ *ᵥ a.w366591 z)) ∧ D.w062698 (v930430 D γ *ᵥ a.w366591 z) (v089970 γ x) (v089970 γ y) := by
  have a1 : v298013 D (D.e2 (v930430 D γ *ᵥ a.w366591 z)) := by
    rw [← mul_nonsing_inv_cancel_right (v930430 D γ) (D.e2 _) (w611667 h).1.1, w275632 h]
    exact w165106 (w165106 (w611667 h).1 (w038680 w109143 a z)) (N.w019269.v449048 (w611667 h).1 (mul_nonsing_inv _ (w611667 h).1.1))
  exact ⟨a1, (w354353 w109143 hx (w611667 h).1 ((w611667 h).2.2 x hx) a1).2
    (w275632 h _ ▸ (w354353 w109143 hx (w038680 w109143 a z) t (w611667 h).1).1 ((w611667 h).2.2 y t.1))⟩
theorem w322883 (w109143 : w781405) (h : w323984 D.L D.y₀ γ) (a : D.w498032) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (t : D.w062698 (v930430 D γ *ᵥ a.w366591 z) (v089970 γ x) y) : ∃ y', D.w062698 (a.w366591 z) x y' ∧ y = v089970 γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (w911380 w109143 (w285406 h hx) (w996399 w109143 h a z hx t').1 t).symm.trans
    (w911380 w109143 (w285406 h hx) (w996399 w109143 h a z hx t').1 (w996399 w109143 h a z hx t').2)⟩
def w062362 (w109143 : w781405) (h : w323984 D.L D.y₀ γ) (a : D.w498032) : D.w498032 where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := v089970 γ '' a.K
  w115587 := ⟨a.w115587.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => w285406 h (a.w115587.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  w067924 i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.w067924 i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.w067924 i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [w469468]; exact (w996399 w109143 h a z m t).2⟩
  w236842 := by
    obtain ⟨B, hB⟩ := a.w236842
    refine ⟨‖LinearMap.toContinuousLinearMap (w656176 ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [w469468] at tr ⊢
    obtain ⟨y, t', rfl⟩ := w322883 w109143 h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.w115587.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (w656176 ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem w073575 (w109143 : w781405) (h : w323984 D.L D.y₀ γ) (a : D.w498032) (z : Fin a.m → ℂ) :
    (w062362 w109143 h a).w366591 z = v930430 D γ *ᵥ a.w366591 z := w469468 ℂ γ a.N z
theorem w729882 (w109143 : w781405) (cn : w731612) (w092225 : w388141) (h : w323984 D.L D.y₀ γ) (h' : w323984 D.L D.y₀ γ⁻¹) {a : D.w498032} {k f}
    (l : w135607 a k f) : w135607 (w062362 w109143 h a) k (v276258 D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (w092225 D).2.1 (v930430 D γ⁻¹)
  obtain ⟨R, hR⟩ := (w062362 w109143 h a).w115587.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.w825404 (v930430 D γ⁻¹) (v089970 γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (w285406 h (a.w115587.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (w038680 w109143 _ z) _ (w285406 h (a.w115587.2 hx)) y t).2.1 (v930430 D γ⁻¹)
  have c2 := ((cn D).1 _ (w611667 h').1 _ (w285406 h (a.w115587.2 hx)) _ ((w611667 h').2.2 _ (w285406 h (a.w115587.2 hx)))).2.1
    (D.e2 (a.w366591 z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (w611667 h').1 _ t.1 _ ((w611667 h').2.2 _ t.1)).1
  rw [w073575 w109143 h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := w322883 w109143 h a hz (a.w115587.2 hx) t
  rw [← w275632 h', mulVec_mulVec, show v930430 D γ⁻¹ * v930430 D γ = 1 from (w619373 γ).2, one_mulVec, c2, w240270, inv_mul_cancel,
    w087407] at c1
  rw [v276258, w240270, inv_mul_cancel, w087407, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.w825404 _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def w330994 : Prop := ∀ (D : w063846) (M : ℕ) U y, 0 < M → D.w496948 U y → ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧
  (∀ x ∈ D.v460018 U y, ∃ γ ∈ D.w499190 M, ∃ a ∈ 𝒞, v089970 γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.v460018 U y ∧ (∀ j, w684624 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.w387038 M k f ∧ w135607 a k f
theorem w290745 (red : w883958) (w109143 : w781405) (lv : F.w249175) (w599009 : F.w997614) (w665339 : F.w194522) (cn : w731612) (w092225 : w388141) (bp : w412839) : w330994 := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.w499190 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.w499190 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : w473129 D.n, (w343542 (w430843 γ)).mulVec = v089970 γ := fun γ => by
    rw [show w343542 (w430843 γ) = w656176 ℝ γ by ext; simp [w343542, w430843]]; rfl
  have w731930 := fun γ : D.w499190 3 => w599009 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 w207706 using fun p : w473129 D.n × D.w499190 3 => bp D M p.1 c _ _ M0 c0 (w731930 p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, w074002, w561525⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : w473129 D.n × D.w499190 3 | p.1 ∈ PP ∧ (v089970 p.2.1 '' D.v460018 U y ∩ {x | D.v035323 p.1 c x}).Nonempty})
    (f := fun p => (p.1, v089970 p.2.1 '' D.v460018 U y, w656176 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => w665339 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, w062362 w109143 (ib _ p.2.2) '' 𝒞 p, w074002.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := w561525.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ v089970 p.2.1 '' D.v460018 U y = v089970 γ '' D.v460018 U y ∧ w656176 (ZMod M) p.2.1 = w656176 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (v089970 γ x) (by rw [← (w731930 p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := w283727 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (w619373 _).2, ← L.w533388] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← w240270]
      exact (congrArg (D.w062698 · _ _) (w073575 w109143 (ib _ p.2.2) a _)).mpr (w996399 w109143 (ib _ p.2.2) a _ (a.w115587.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨w747348, w583709, k, f, w450000, hf, l⟩ := w207706 p a ha
    refine ⟨?_, fun j => ?_, k, _, w450000, ((w092225 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      w729882 w109143 cn w092225 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (w731930 p.2).2.1.ge (w747348 hx)
      rwa [q, w240270, inv_mul_cancel, w087407]
    · obtain ⟨x, hx, e⟩ := w583709 j
      have : w684624 ((w062362 w109143 (ib _ p.2.2) a).N j) = w656176 ℚ p.2.1⁻¹ *ᵥ w684624 (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (w430843 p.2.1).mulVecLin x = w656176 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (w619373 _).2, one_mulVec]
theorem w575418 (h : w330994) : v715206.w546966 := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.w889875⟩, fun x hx => (c x hx).2.2⟩

end w581521.w964983.Y
