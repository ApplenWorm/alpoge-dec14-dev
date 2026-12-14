import P.M43076

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
theorem v308409 {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (w575353 : 0 ≤ r) (r1 : r < 1) (h : w536022 r (B - 1)) : ∃ B', B * B' = 1 ∧ w536022 1 B' := by
  have h' : w536022 r (1 - B) := by simpa using v480196 h
  have w857491 : ∀ n : ℕ, w536022 (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using v122109
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) w575353 ih h'
  obtain ⟨L, t⟩ := v054060 (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact w857491 n
  refine ⟨L, (sub_eq_zero.1 (w999366 fun ε e => mono (w019138 ((t.const_mul B).const_sub 1) (w281695 (C := 1) w575353 r1)
    (.of_forall fun n => ?_)) e.le)).symm, w019138 t tendsto_const_nhds (.of_forall fun n => v078602 _ _ zero_le_one fun i _ =>
      mono (w857491 i) (by simpa using pow_le_one₀ w575353 r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact w857491 n
theorem w758238 : w725274 := by
  intro w233720 HH HD w276613 p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := w233720 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, w942729⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have w153929 := l' hγ
  have nN := (T.w831843 N hN).1
  have w391106 : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := v308542 (p := p)
  have w087246 := w842474 (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le w087246 n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.w409063 (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (w391106 γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have w033666 : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have w803125 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, w747348, w583709⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (w803125 ▸ ql 18) hr
  rw [w803125] at w747348
  have w692588 : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [w487337, w383175, w973359, hm.2 g hg g' hg', w347699, Matrix.mul_assoc]
  have w962180 : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → w536022 1 B → w536022 1 B' → w536022 ε (ρ g - 1) →
      w536022 ε (B.map (S.a g) - B) → w536022 ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := w073845 e y (add (w421980 e (w555023 S u) (w840775 T g x)) v)
    rwa [w548546, v220620, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', w674330, w399631⟩ := v308409 (by positivity) (ql 18) w747348
  have w532672 : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [w583709 g hg, mul_eq_one_comm.1 w674330, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w487337, w674330, w664319, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [w487337, a, Matrix.mul_assoc, ← w692588 B₁ g hg.1 γ w153929, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        w692588 B₁ γ w153929 _ (w391106 γ g hg).1, w583709 _ (w391106 γ g hg)]
    exact congrFun (congrFun this i) j
  have w535036 : w536022 ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    w962180 _ _ _ _ (by positivity) w674330 (w305471 (ql 18).le w747348) w399631 (mono (hr γ w153929) (pow_le_pow_of_le_one q0.le w087246.le (by norm_num))) (by
      have := v121055 (w840775 T γ w747348) w747348
      rwa [w448358, w664319, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, w485701⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt w033666 (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, w532672 i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, w532672 i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (w535036 i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have w282388 : w536022 ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have w376859 : w536022 ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have w932640 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) w485701
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have w953869 : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', w630743, w367541⟩ := v308409 (by positivity) (ql 13) w282388
  have w523663 : w536022 1 (B₁ * D) := w073845 zero_le_one (w305471 (ql 18).le w747348) (w305471 (ql 13).le w282388)
  have w386597 : w536022 1 (D' * B₁') := w073845 zero_le_one w367541 w399631
  have w571457 : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, w630743, Matrix.one_mul, w674330]
  have w247127 : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [w487337, w953869 g hg, ← Matrix.mul_assoc, w583709 g hg]
  have w187560 : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← w932640, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w674330, Matrix.one_mul, w487337, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 w571457
  have w548667 : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, w664319]
    | succ k ih => rw [pow_succ, w487337, ih, fU g hg l]
  have w850106 : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ w536022 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, v220620, w309198, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, v122109⟩
    | succ k ih =>
      rw [pow_succ', w692588 B γ w153929 _ (N.pow_mem w153929 k), ih.1, w487337, w548667 γ w153929 le_rfl, ← Matrix.mul_assoc, w187560, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, w073845 zero_le_one (w305471 (ql 13).le w376859) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, w823203⟩ := w276613 p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono w376859 (by simpa using pow_le_pow_of_le_one q0.le w087246.le (by norm_num : 1 ≤ 14))) (w942729.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, w536022 ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨w027302, ha, ha'⟩ := hc ε e
    obtain ⟨w219439, hb, hb'⟩ := (T.w831843 N hN).2.2.1 w027302 ha
    obtain ⟨M, hM, hM1, hM2⟩ := v275329 T B e hb
    obtain ⟨η, w512593, hη⟩ := (T.w831843 M hM).2.2.2
    obtain ⟨k, hk⟩ := w823203 _ (min ε η) l (lt_min e w512593)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have w917453 := (hb' (hM1 h1)).1
    have w749756 := N.pow_mem w153929 k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem w749756) hg) (N.inv_mem w917453), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := w962180 B B' g₁ ε e.le w571457 w523663 w386597 (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, w571457, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := w073845 e.le (w850106 k).2 (w840775 T (γ ^ k) (w840775 T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, w692588 B _ w749756 _ (N.mul_mem hh.1 w917453), w692588 B _ hh.1 _ w917453, y, w487337 S h, ← Matrix.mul_assoc _ (B.map _), w247127 h hh, w487337,
      ← Matrix.mul_assoc _ (B.map _), (w850106 k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [w448358, w448358, w664319, w664319, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨w102596, hc', lc⟩ := T.w344779 _ z0
  obtain ⟨M, hM, w234606⟩ := (T.w831843 N hN).2.2.1 w102596 hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, w571457, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    w421980 (by positivity) (w073845 (by positivity) w523663 t1) w386597⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (w999366 fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (w234606 hg).1 (lc g (w234606 hg).2) ε e
    have := v121055 (w840775 T k a) a
    rwa [w448358, w548667 k (w234606 hk).1 (lc k (w234606 hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, w571457, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine w421980 (by positivity) (w073845 (by positivity) w523663 ?_) w386597
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [w247127 g ⟨(w234606 hg).1, this⟩, iB', z']
      simpa using v665726 (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (w234606 hg).1 (lc g (w234606 hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have w617143 := (w427508 S g).2
    have w674330 : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (w427508 S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ w674330)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (v680860 b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ w674330 two_ne_zero) (by positivity)))
    convert this using 1
    simp only [w342987.z, sub_smul]; abel
end w581521.w476154.X
