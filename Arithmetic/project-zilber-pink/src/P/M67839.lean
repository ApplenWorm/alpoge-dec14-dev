import P.M25505
import P.M70619
import P.M95820
import P.M64142
import P.M24257

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix Filter Topology w581521.L w581521.w234091
open w810138 (w478944)
variable {n m k : ℕ} {L : w148367 n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem w600122 (f : R →+* S) (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem w101144 (f : R →+* S) (A : w892880 m n R) (x : w295602 n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem w020752 {g : w427199 n R} (h : ∀ a : w295602 n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : w954675 L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (w447472 L R)) (g := (LinearMap.mulRight R g).comp ((w447472 L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : w295602 n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem w883293 (f : R →+* S) {g : w427199 n R} (h : w954675 L g) : w954675 L (g.map f) := w020752 fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, w600122, w101144] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem w033987 (f : R →+* S) (i : Function.Injective f) {g : w427199 n R} (h : w954675 L (g.map f)) : w954675 L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, w600122, w101144] using h (f ∘ x))
end

theorem w418333 (A : w892880 m n ℤ) (B : w892880 n k ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w932100 (A : w892880 m n ℚ) (B : w892880 n k ℚ) : w343542 (A * B) = w343542 A * w343542 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w841299 {α : w427199 n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem w476878 (lv : F.w249175) : w588558 := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (w964983.P.v456095 lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (w954675.w825663 a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := w033987 (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : w473129 D.n, w954675 D.L γ.1 → ∀ y ∈ D.X, v089970 γ y ∈ D.X → v089970 γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (w883293 (Int.castRingHom ℝ) a).w715738 (w619373 γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : v089970 γ y ∈ D.X := v286093.w555126 γ ▸ v
  exact ⟨γ, v568754.w648609 lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.v308409 γ.mul_inv) _ v ((w303234 γ y).symm ▸ u) ⟨x, t, rfl⟩,
    w303234 γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : w892880 m n ℚ_[ℓ]}
abbrev w954871 (ℓ : ℕ) [Fact ℓ.Prime] (A : w892880 m n ℤ) : w892880 m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem v596482 : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem v023688 (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem w385141.mono (h : w385141 ℓ a g) (l : b ≤ a) : w385141 ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ v596482.le (neg_le_neg l))
theorem w385141.add (h : w385141 ℓ a g) (h' : w385141 ℓ a g') : w385141 ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem w385141.v480196 (h : w385141 ℓ a g) : w385141 ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem w385141.v078602 {ι : Type} {s : Finset ι} {f : ι → w892880 m n ℚ_[ℓ]} (h : ∀ x ∈ s, w385141 ℓ a (f x)) : w385141 ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => w385141.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem w385141.mul {w : w892880 n k ℚ_[ℓ]} (h : w385141 ℓ a g) (h' : w385141 ℓ b w) : w385141 ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans v596482).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem w385141.smul (h : w385141 ℓ a g) (b : ℤ) : w385141 ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans v596482).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem w835138 (A : w892880 m n ℤ) : w385141 ℓ 0 (w954871 ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem w244208 {A B : w892880 m n ℤ} {j : ℕ} : w217210 (ℓ ^ j) A B ↔ w385141 ℓ j (w954871 ℓ A - w954871 ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem w385141.v821038 {c : ℤ} {g : w892880 m n ℚ_[ℓ]} (h : w385141 ℓ c g) (x : w295602 n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem w581706 {A : w892880 m n ℤ} {α : w892880 m n ℚ} {e : ℕ} (h : w277309 A = (ℓ ^ e : ℚ) • α) :
    w954871 ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem w281695 : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (v596482 (ℓ := ℓ))).inv_tendsto_atTop
theorem w950437 {x : ℕ → w892880 m n ℚ_[ℓ]} (h : ∀ j : ℕ, w385141 ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) w281695
theorem w630870 (g : w892880 m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, w385141 ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (v596482 (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → w427199 n ℤ} {h h' : w427199 n ℚ_[ℓ]}
theorem w897292 (t : w977758 ℓ u h) (j : ℕ) : w385141 ℓ j (h - w954871 ℓ (u (ℓ ^ j))) := t j
theorem w927973 (t : w977758 ℓ u h) : Tendsto (fun j => w954871 ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (w950437 (w897292 t)).const_sub h
theorem w554129 (c : w966720 u) : ∃! h, w977758 ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → w385141 ℓ j (w954871 ℓ (u (ℓ ^ j')) - w954871 ℓ (u (ℓ ^ j))) := fun j j' l =>
    w244208.1 (w125699 (c _ _ (v023688 j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) w281695)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (w927973 a) (w927973 b)
theorem w460459 : w954871 ℓ (1 : w427199 n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem w046934 (t : w977758 ℓ u h) : w385141 ℓ 0 h := by
  have := (w897292 t 0).add (w835138 (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem w788073 (t : w977758 ℓ u h) {j : ℕ} (c : w217210 (ℓ ^ j) (u (ℓ ^ j)) 1) : w385141 ℓ j (h - 1) := by
  have := (w897292 t j).add (w244208.1 c)
  rwa [sub_add_sub_cancel, w460459] at this
theorem w502637 (t : w977758 ℓ u h) (t' : w977758 ℓ u' h') : w977758 ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((w897292 t' j).mul (w046934 t)).mono (add_zero _).ge).add (((w835138 (u' (ℓ ^ j))).mul (w897292 t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem v999886 {v : ℕ → w427199 m ℤ} {w : w427199 m ℚ_[ℓ]} {A B : w892880 m n ℤ} (t : w977758 ℓ u h) (t' : w977758 ℓ v w)
    (c : ∀ N, 0 < N → w217210 N (v N * A) (B * u N)) : w * w954871 ℓ A = w954871 ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : w427199 m ℚ_[ℓ] × w427199 n ℚ_[ℓ] => q.1 * w954871 ℓ A - w954871 ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((w927973 t').prodMk_nhds (w927973 t)))) (w950437 fun j => by
      have := w244208.1 (c _ (v023688 (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem w342782 (c : ∀ N, 0 < N → w217210 N (u N) 1) : w977758 ℓ u 1 := fun j => by
  have := w244208.1 (w125699 (c _ (v023688 (ℓ := ℓ) j)))
  rw [w460459] at this
  exact this

theorem w147385 {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : w478944 x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem v453658 (lv : F.w249175) (w482155 : w700457) (S : w911996) : w993993 S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.w180751 σ y y u → w966720 u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨w554129 (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.w687699 ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (v286093.v834731 y).symm, fun _ _ => w608540⟩, w342782 fun _ _ => w608540⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (w476878 lv D).2 γ c y m d.symm
    have t1 := w587449 (e N q) (w608540 (A := u N))
    have t2 := w587449 (w608540 (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact w917721 (w125699 t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (v405338.w864450 (w147385 (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((v674970 D (w964141 C) _ _ _ _ c).2.2.1 _ (inv_mem (w912113 (dvd_mul_right 3 M) i))).1
    rw [w303234] at e
    exact ⟨_, e, w917721 (co e _ _ q' (dvd_mul_left M 3)) (w825642 (dvd_mul_left M 3)
      (by simpa using w587449 (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, w502637 c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := w554129 (ℓ := ℓ) (co d)
    have o := (w554129 ((co d).mul (co b))).unique (w502637 c f) (w342782 e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, w020752 fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : w427199 D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (w927973 c)) (w950437 fun j => by
          have := w244208.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (v023688 (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, w600122, w101144] at this
          exact this))⟩, w046934 c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, w575353, j, -⟩ := w404253 x x
    have := v999886 (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (w342782 (u := fun _ => 1) fun _ _ => w608540) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine w482155 D C σ y u b A ?_ N k q
      rw [j, show w729349 ((r : ℚ) • x) = (r : ℝ) • w729349 x from funext fun _ => by simp [w729349], mulVec_smul, show _ *ᵥ w729349 x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [w684624] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 w575353.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end w581521.w355979
