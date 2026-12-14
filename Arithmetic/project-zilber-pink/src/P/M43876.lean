import P.M87236
import P.M70550

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Matrix
open w581521.L (w656176 w619373 w283727)
theorem w183640 (red : w883958) (w665339 : F.w194522) (cn : w731612) (w092225 : w388141) (bp : w412839) (D : w063846) (M : ℕ) (U : w508236 D.n) (y : w295602 D.n ℝ) (M0 : 0 < M)
    (h : D.w496948 U y) : ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧ (∀ x ∈ D.v460018 U y, ∃ γ ∈ D.w499190 M, v089970 γ '' D.v460018 U y = D.v460018 U y ∧
      ∃ a ∈ 𝒞, v089970 γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.v460018 U y ∧ (∀ j, w684624 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.w387038 M k f ∧ w135607 a k f := by
  have w109143 := L.w337615
  have lv := L.w229411
  have w599009 := L.w748808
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
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.w963817, ← e1, ← L.w963817, inv_mul_cancel, L.v834731], _,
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
end w581521.w964983.Y
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w748115)
open w964983.P (w350410)
open w240050.w620167 (w823596)

variable {H D : w063846} {z : w295602 D.n ℝ} {q : ℝ} {x : w295602 H.n ℝ}
theorem w842049.w178655 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : w842049 H D φ z q) (y : w295602 H.n ℝ) : w178655 D.L (φ *ᵥ y + z) * φ = φ * w178655 H.L y :=
  w190283 w883966 (w102928 _ (w393643 (h.w215231 y)))
theorem w842049.w814766 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : w842049 H D φ z q) (y : w295602 H.n ℝ) :
    φᵀ * w814766 D.L (φ *ᵥ y + z) * φ = q • w814766 H.L y := by
  rw [L.w814766, L.w814766, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.w178655, ← Matrix.mul_assoc, h.w825663,
    smul_neg, smul_mul_assoc]
theorem w842049.v037707 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : w842049 H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have w253539 := w915505 (h.mem _ w350410)
  obtain ⟨b, k, e⟩ := (w764984 _ D.L _ w253539).1.surjOn ((w770728 (h.mem _ w350410)).ge m)
  obtain ⟨b, rfl⟩ := (((w764984 _ D.L _ w253539).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (w555077 (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (w555077 (h.w215231 _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [w159910 w253539, mulVecLin_apply] at k
  have k' : b ∈ w283160 H.L H.y₀ := ⟨h.inj (by rw [← w555077 (h.w178655 _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, w665977 w883966 (h.hom b), ← Matrix.mul_assoc,
      h.w814766, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (w062206 H.mem).1.ge ⟨b, k', ((w392670 k').2 (h.inj ?_)).symm⟩
  have := (w392670 k).1 e.symm
  rwa [mulVec_add, mulVec_add, w555077 (w665977 w883966 (h.hom b)), w555077 (w190283 w883966 (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.v930430,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : v699051 H) {U : w508236 H.n} (h : ∀ y ∈ H.X, y ∈ w398963 U) : U = ⊤ := by
  have a : w240050.w620167.v424036 H ≤ w398963 (sInf {U | ∀ y ∈ H.X, y ∈ w398963 U}) := Submodule.span_le.2 fun y m => w791294.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ w398963 V) → sInf {U | ∀ y ∈ H.X, y ∈ w398963 U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => w034229.2
    (w691207 (L := H.L) x ▸ a (w240050.w620167.v714870 _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span w350410)
  rw [e] at this
  exact (w934931 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem w421457 {A A' : w427199 H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.w499190 M, w277309 γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : w427199 H.n ℤ →+* w427199 H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : w427199 H.n ℚ) (B : w427199 H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : w473129 H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : w277309 γ = A := t A B b
  have g' : ∀ y, v089970 γ y = w343542 A *ᵥ y := fun y => by rw [← g, w555943]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show w343542 A *ᵥ w343542 A' *ᵥ y = y by
      rw [mulVec_mulVec, ← w932100, e, w261683, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← w964983.Y.w902578, ← w964983.Y.w902578, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem w018580 {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (w708367.w773418.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem v625225 (s : v699051 H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.w499190 K,
    v089970 γ '' ((w343542 φ).mulVec '' H.X) = (w343542 φ).mulVec '' H.X → ∃ γ' ∈ H.w499190 3, w277309 γ * φ = φ * w277309 γ' := by
  obtain ⟨ψ, i⟩ := w978337 r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := w018580 ψ, w018580 φ
  have c : ∀ A B : w427199 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.w499190 (3 * (d * d')), v089970 γ '' ((w343542 φ).mulVec '' H.X) = (w343542 φ).mulVec '' H.X → w277309 γ * φ = φ * (ψ * (w277309 γ * φ)) ∧
      H.Hom H (ψ * (w277309 γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (w277309 γ * φ) - 1 : w427199 H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, w066881⟩ := ((w229411 D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, w343542 φ *ᵥ x = w343542 (w277309 γ * φ) *ᵥ y := fun y p => by
      rw [w932100, w555943, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : w277309 γ * φ = φ * (ψ * (w277309 γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : w508236 H.n).map φ.mulVecLin).comap (w277309 γ * φ).mulVecLin) fun y p => w034229.2
        (w211200 φ ▸ (e y p).imp fun _ t => ⟨w889875, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (w277309 γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← w206999 w (a x).symm, ← w206999 (a _).symm w, ← w555077 w]
      exact congrArg (· * φ) (w787498 m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change w343542 _ *ᵥ y ∈ _
      rwa [w932100, ← mulVec_mulVec, ← t, mulVec_mulVec, ← w932100, ‹ψ * φ = 1›, w261683, one_mulVec]
    choose B b using w066881
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (w277309 γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [w277309, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, w042049⟩, r1, r2, w080042⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (v089970 γ⁻¹ '' ·) e, ← w963817, inv_mul_cancel, v834731])
  obtain ⟨γ', g, t⟩ := w421457 (c _ _ (by rw [← w206999 p1 r1, show w277309 γ * w277309 γ⁻¹ = 1 from (w619373 γ).1, w883966])) p2 r2 w042049 w080042
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : v699051 H) (s : v699051 D) (b : w748115 H D φ N X)
include s' s b
theorem w914547 : w842049 H D (w343542 φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : w427199 D.n ℝ, (∀ T, w823596 D T → A * T = T * A) → A * w343542 φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := v452872 s' s b
  have n0 := w708367.w951349 s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (w381899 (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := w978337 b.2.1
  refine ⟨⟨h, by rw [w611040, Matrix.zero_mul], fun y m => (add_zero (w343542 φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (w343542 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← w932100, l, w261683, one_mulVec], w307637 fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (w708367.w951349 s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w708367.w951349 s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, w891079, w891079,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← w708367.w058865 s' s b (w206999 (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).w603763, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end w581521.w569026.w544176
