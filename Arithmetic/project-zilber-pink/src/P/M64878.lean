import P.M32708
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w175273.w534748
open Matrix w581521 w581521.L Complex
open w228282 (w534672 v954721 v556251 w989219 v043199 dim w316019 w924622)

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {w060384 : Set A → Prop} {R : A → A → Prop} {N : ℕ} {V W W' : Set A}
theorem w423299 (hb : IsGreatest (v043199 X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (v043199 X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.elim fun _ e => e.2.subset.trans fun _ => And.left⟩⟩
theorem w487861 (hb : IsGreatest (v043199 X 𝓕 X) N) (hW : w989219 X 𝓕 W) (hW' : w989219 X 𝓕 W') (h : W ⊂ W') :
    dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ v043199 X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, w423299 hb W⟩
  refine le_csSup ⟨N, w423299 hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem w090872 (hb : IsGreatest (v043199 X 𝓕 X) N) (h : IsLeast {S | w060384 S ∧ W ⊆ S} V) :
    w316019 X 𝓕 w060384 W = dim X 𝓕 V - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 V) :=
    ⟨⟨V, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ csSup_le' fun _ ⟨c, u, v⟩ =>
      le_csSup ⟨N, w423299 hb T⟩ ⟨c, u, fun i => ⟨(v i).1, (v i).2.trans (h.2 ⟨a, b⟩)⟩⟩⟩
  rw [w228282.w316019, this.csInf_eq]
theorem w460306 (h : w924622 X 𝓕 w060384 R N) (hV : w989219 X 𝓕 V) : {Q | Maximal (fun S => w060384 S ∧ S ⊆ V) Q}.Finite ∧
    ∀ S, w060384 S → S ⊆ V → ∃ Q, Maximal (fun S => w060384 S ∧ S ⊆ V) Q ∧ S ⊆ Q := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine ⟨(h3 V hV).subset fun Q m => ⟨h1 Q m.1.1, m.1.2, fun W a b c => ?_⟩, fun S a b => ?_⟩
  · obtain ⟨T, t⟩ := h2 W a
    have := w487861 hb a (h1 T t.1.1) (t.1.2.ssubset_of_ne fun e => b.2 (m.2 ⟨e ▸ t.1.1, c⟩ b.1))
    rw [w090872 hb t, w090872 hb (V := Q) ⟨⟨m.1.1, subset_rfl⟩, fun _ => And.right⟩]
    omega
  have w236842 : BddAbove (dim X 𝓕 '' {W | (w060384 W ∧ W ⊆ V) ∧ S ⊆ W}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (w423299 hb W)⟩
  obtain ⟨Q, ⟨u, v⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨S, by exact ⟨⟨a, b⟩, subset_rfl⟩⟩) w236842
  exact ⟨Q, ⟨u, fun T t l => by_contra fun n => absurd (le_csSup w236842 ⟨T, ⟨t, v.trans l⟩, rfl⟩)
    (e ▸ not_le.2 (w487861 hb (h1 Q u.1) (h1 T t.1) ⟨l, n⟩))⟩, v⟩
theorem v207764 (o : 1 ∈ 𝓕) (m : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, F * G ∈ 𝓕) (hV : w989219 X 𝓕 V) {𝒬 : Set (Set A)} (f : 𝒬.Finite) :
    (∀ Q ∈ 𝒬, v556251 X 𝓕 Q ∧ ¬V ⊆ Q) → ∃ F ∈ 𝓕, (∀ Q ∈ 𝒬, ∀ p ∈ Q, F p = 0) ∧ ¬∀ p ∈ V, F p = 0 := by
  have x : V ⊆ X := hV.1.elim fun _ e => e.2.subset.trans fun _ => And.left
  induction 𝒬, f using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨1, o, by simp, fun h => hV.2.1.elim fun p a => one_ne_zero (h p a)⟩
  | insert _ _ ih =>
    intro h
    rw [Set.forall_mem_insert] at h
    obtain ⟨⟨⟨T, t, rfl⟩, n⟩, h⟩ := h
    obtain ⟨F, a, b, c⟩ := ih h
    obtain ⟨G, d, e⟩ : ∃ G ∈ T, ¬∀ p ∈ V, G p = 0 := by_contra fun z => n fun p v => ⟨x v, fun G d =>
      by_contra fun e => z ⟨G, d, fun w => e (w p v)⟩⟩
    refine ⟨F * G, m F a G (t d), Set.forall_mem_insert.2 ⟨fun p v => mul_eq_zero_of_right _ (v.2 G d),
      fun Q u p v => mul_eq_zero_of_left (b Q u p v) _⟩, fun z => ?_⟩
    exact (hV.2.2 _ _ ⟨{F}, Set.singleton_subset_iff.2 a, rfl⟩ ⟨{G}, Set.singleton_subset_iff.2 (t d), rfl⟩ fun p v =>
      (mul_eq_zero.1 (z p v)).imp (fun w => ⟨x v, by simpa⟩) fun w => ⟨x v, by simpa⟩).elim
      (fun w => c fun p v => (w v).2 F rfl) fun w => e fun p v => (w v).2 G rfl
end

theorem w401648 {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ w534672 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast ℂ _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Module.Basis.ofVectorSpace ℚ ℂ
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : ℂ) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)

variable {n : ℕ} {D : w194980 n} {μ₀ μ : Fin n → ℂ} {Γ : Subgroup (GL (Fin n) ℤ)}
theorem w783970 (φ : ℂ →ₗ[ℚ] ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℂ) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
section
variable {K : Type} [Field K] [CharZero K] {s v : Fin n → K}
theorem w953561 (x : Fin n → ℚ) : ad D.L K (v508012 K x) = (ad D.L ℚ x).map Rat.cast := by
  ext; simp [ad, v508012, Matrix.sum_apply]
theorem w349639 {s : Fin n → ℚ} {k : ℕ} (h : s ∈ w779923 D.L D.w ℚ k) : v508012 K s ∈ w779923 D.L D.w K k := funext fun i => by
  simpa [w953561, v508012, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → K) (congrFun h i)
theorem v460018 (h : s ∈ w779923 D.L D.w K 2) : ad D.L K s * ad D.L K (v508012 K D.w) = 0 ∧
    ad D.L K (v508012 K D.w) * ad D.L K s = (2 : K) • ad D.L K s := by
  have d := congrArg (Rat.castHom K).mapMatrix D.deg
  rw [map_mul, map_mul, map_sub, map_sub, map_one, map_ofNat, map_zero,
    show (Rat.castHom K).mapMatrix (ad D.L ℚ D.w) = _ from (w953561 D.w).symm] at d
  have e := w343292 (L := D.L) (v508012 K D.w) s
  rw [show ad D.L K (v508012 K D.w) *ᵥ s = _ from h, w758509, Nat.cast_ofNat, eq_sub_iff_add_eq] at e
  generalize ad D.L K (v508012 K D.w) = W at d e
  generalize ad D.L K s = S at e
  have e' : W * S = S * (W + 2) := by rw [← e, two_smul]; noncomm_ring
  have a : S * ((W + 2) * (W + 1) * W) = 0 := by
    rw [← zero_mul S, ← d, mul_assoc _ _ S, show (W - 2) * S = S * W by rw [sub_mul, e']; noncomm_ring, ← mul_assoc _ S,
      mul_assoc _ _ S, show (W - 1) * S = S * (W + 1) by rw [sub_mul, e']; noncomm_ring, ← mul_assoc _ S, e']
    noncomm_ring
  have z : S * W = 0 := (smul_eq_zero_iff_right (show ((24 : ℕ) : K) ≠ 0 by norm_num)).1 (by
    rw [Nat.cast_smul_eq_nsmul, show (24 : ℕ) • (S * W) = S * (W * (W - 1) * (W - 2)) * (2 * W + 6) -
      S * ((W + 2) * (W + 1) * W) * (2 * W - 6) by noncomm_ring, a, d]; simp)
  exact ⟨z, by rw [← e, z, add_zero]⟩
theorem w883393 (h : s ∈ w779923 D.L D.w K 2) {k : ℕ} (a : v ∈ w779923 D.L D.w K (k + 1)) : ad D.L K s *ᵥ v = 0 :=
  (smul_eq_zero_iff_right (Nat.cast_ne_zero (R := K).2 k.succ_ne_zero)).1 (by
    rw [← mulVec_smul, ← show ad D.L K (v508012 K D.w) *ᵥ v = _ from a, mulVec_mulVec, (v460018 h).1, zero_mulVec])
theorem w613177 (h : s ∈ w779923 D.L D.w K 2) {k : ℕ} (a : v ∈ w779923 D.L D.w K (k + 1)) (x : Fin n → K) :
    ad D.L K s *ᵥ ad D.L K v *ᵥ x = 0 := by
  rw [v511422, w883393 h a, w605519 v, w883393 (s := ad D.L K s *ᵥ x) ((mulVec_mulVec _ _ _).trans (by
    rw [(v460018 h).2, smul_mulVec, Nat.cast_ofNat])) a, w611040, zero_mulVec, neg_zero, add_zero]
end
theorem w001567 {s : Fin n → ℚ} (m : s ∈ D.u) (z : Fin n → ℚ) : ad D.L ℚ s *ᵥ z ∈ D.u := by
  have h : ad D.L ℚ D.w *ᵥ s = (2 : ℚ) • s := D.low m
  have w : ad D.L ℚ s * ad D.L ℚ D.w = 0 := (v460018 (D.low m)).1
  have c := fun x (a : ad D.L ℚ D.w *ᵥ x = 0) b => D.w481399 x (a.trans (by simp)) b s (D.low m)
  by_cases k : D.w ⬝ᵥ w825663 D.L ℚ *ᵥ D.w = 0
  · rw [(smul_eq_zero_iff_right two_ne_zero).1 (h.symm.trans (c _ (w567354 _) k)), w611040, zero_mulVec]; exact zero_mem _
  obtain ⟨x, x1, w838305⟩ : ∃ x, ad D.L ℚ D.w *ᵥ x = 0 ∧ ad D.L ℚ s *ᵥ x = (2 : ℚ) • ad D.L ℚ s *ᵥ z :=
    ⟨((ad D.L ℚ D.w - 1) * (ad D.L ℚ D.w - 2)) *ᵥ z, by rw [mulVec_mulVec, ← mul_assoc, D.deg, zero_mulVec], by
      rw [mulVec_mulVec, ← mul_assoc, mul_sub _ _ 1, w, zero_sub, mul_one, neg_mul, mul_sub, w, zero_sub, neg_neg, mul_two,
        add_mulVec, two_smul]⟩
  have := c (x - (x ⬝ᵥ w825663 D.L ℚ *ᵥ D.w / D.w ⬝ᵥ w825663 D.L ℚ *ᵥ D.w) • D.w) (by
    rw [mulVec_sub, mulVec_smul, x1, w567354, smul_zero, sub_zero]) (by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ k, sub_self])
  rw [w550753, w758509, sub_mulVec, smul_mulVec, h, w605519, w838305, sub_eq_zero] at this
  exact (D.u.smul_mem_iff two_ne_zero).1 (neg_mem_iff.1 (this ▸ D.u.smul_mem _ (D.u.smul_mem _ m)))
theorem v159054 (h : μ ∈ v202846 D μ₀) {s : Fin n → ℂ} (m : s ∈ w534672 ℂ (D.u : Set (Fin n → ℚ))) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, w605519, add_right_inj]
  refine (Submodule.span_le (p := LinearMap.eqLocus (-(ad D.L ℂ μ).mulVecLin) LinearMap.id)).2 ?_ m
  rintro _ ⟨s, m, rfl⟩
  refine (w605519 (v508012 ℂ s) μ).symm.trans ?_
  obtain ⟨J, v, t, j, a, b, rfl⟩ := connectedComponentIn_subset _ _ h
  have q := w349639 (K := ℂ) (D.low m)
  have c : ∀ x : Fin n → ℚ, v337716 (v508012 ℝ x) = v508012 ℂ x := fun x => funext fun _ => ofReal_ratCast _
  have a' : v337716 v ∈ w779923 D.L D.w ℂ (0 + 1) := by
    change _ = _
    rw [← c, w108612, ← w801708, show ad D.L ℝ (v508012 ℝ D.w) *ᵥ v = _ from a]; simp
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (v337716 v) * (1 + (2 : ℂ)⁻¹ • ad D.L ℂ (v337716 v)) := by
    rw [w108612, mul_add, mul_one, mul_smul_comm, pow_two, add_assoc]
    ext i k; simp [mul_apply, one_apply, apply_ite ofReal]
  rw [e, ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, w613177 q (k := 1) b, add_zero, add_mulVec, one_mulVec, mulVec_add,
    ← mulVec_mulVec, w613177 q a', add_zero, show (fun i => -I * J i - D.w i / 2) = -I • v337716 J - (2 : ℂ)⁻¹ • v508012 ℂ D.w from
      funext fun i => by simp [v337716, v508012, div_eq_inv_mul], mulVec_sub, mulVec_smul, mulVec_smul, w605519 _ (v508012 ℂ D.w),
    show ad D.L ℂ (v508012 ℂ D.w) *ᵥ v508012 ℂ s = _ from q, w605519, w108612, ← c s, ← w801708, j.2.2.2 _ (w349639 (D.low m)), c]
  ext i; simp [v337716, v508012]
theorem w785338 (p : Fin n → ℂ) : Eqv D Γ p p := ⟨1, one_mem _, 0, zero_mem _, by simp [w611040]⟩

theorem w476468 : w006054 := fun n D μ₀ _ Γ a _ => by
  obtain ⟨r, hr⟩ : ∃ r : (Fin n → ℚ) →ₗ[ℚ] Fin n ⊕ Fin n → ℚ, ∀ x, r x = Sum.elim (fun _ => 0) x :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ LinearMap.inr ℚ _ _, fun x => funext fun i => by
      cases i <;> rfl⟩
  constructor
  · rintro _ ⟨G, g, u, e, rfl⟩
    obtain ⟨_, μ, ⟨m, p⟩, -⟩ := e
    have k : ∀ x ∈ G, ∀ y ∈ G.comap r, ad D.L ℚ (x ∘ .inr) *ᵥ y ∈ G.comap r := fun x b y c => by
      have := g x b _ c
      rw [hr, Sum.elim_comp_inl, Sum.elim_comp_inr, show ad D.L ℚ _ *ᵥ (fun _ => 0) = fun _ => 0 from mulVec_zero _, ← hr] at this
      exact this
    refine ⟨G.comap r, μ, m, fun x b y c => by simpa only [hr, Sum.elim_comp_inr] using k _ b y c,
      fun s b => (congrArg (· ∈ G) (hr s)).mpr (u s b).2, fun x b => w401648.2 fun φ => ?_, congrArg _ (Set.ext fun ν =>
        and_congr_right fun _ => ?_)⟩
    · rw [w605519, w953561, ← mulVec_neg, w783970, show φ ∘ (-μ) = -(φ ∘ μ) from funext fun _ => map_neg φ _, mulVec_neg, ← w605519]
      exact k _ (w401648.1 p φ) x b
    rw [← Submodule.sub_mem_iff_left _ p, w401648, w401648]
    exact forall_congr' fun φ => (congrArg (· ∈ G) ((hr _).trans (funext fun i => by cases i <;> simp))).to_iff.symm
  rintro p ⟨m, U, f, u, ⟨-, c⟩, b, w338389, e⟩
  obtain ⟨G, g⟩ : ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ), ∀ x, x ∈ G ↔ x ∘ .inl ∈ U ∧ x ∘ .inr - f *ᵥ x ∘ .inl ∈ D.u :=
    ⟨U.comap (LinearMap.funLeft ℚ ℚ .inl) ⊓ D.u.comap (LinearMap.funLeft ℚ ℚ .inr - f.mulVecLin ∘ₗ LinearMap.funLeft ℚ ℚ .inl),
      fun _ => Iff.rfl⟩
  have k : ∀ μ, Sum.elim a μ ∈ w534672 ℂ (G : Set (Fin n ⊕ Fin n → ℚ)) ↔ μ - p ∈ w534672 ℂ (D.u : Set (Fin n → ℚ)) := fun μ => by
    rw [← Submodule.add_mem_iff_left _ e, sub_add_sub_cancel, w401648, w401648]
    refine forall_congr' fun φ => (g _).trans ((and_iff_right (w401648.1 c φ)).trans (congrArg (· ∈ D.u) ?_).to_iff)
    exact (congrArg (φ ∘ μ - ·) (w783970 φ f a).symm).trans (funext fun _ => (map_sub φ _ _).symm)
  refine ⟨G, fun x h y h' => (g _).2 ?_, fun s h => ⟨(g _).2 ⟨u h, sub_mem (zero_mem _) (w338389 s h)⟩,
    (g _).2 ⟨zero_mem _, sub_mem h (w338389 _ (zero_mem _))⟩⟩, ⟨p, p, rfl, w785338 p⟩, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rw [g] at h h'
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine ⟨(b _ h.1 _ h'.1).1, ?_⟩
    convert sub_mem (sub_mem (w001567 h.2 (y ∘ .inr)) (w001567 h'.2 (f *ᵥ x ∘ .inl))) (b _ h.1 _ h'.1).2 using 1
    rw [w605519 (_ - _) (f *ᵥ _), w550753, sub_mulVec, mulVec_sub]; abel
  · rintro ⟨_, rfl, h⟩
    exact ⟨_, ⟨m, (k _).2 (by rw [sub_self]; exact zero_mem _)⟩, h⟩
  rintro ⟨μ, ⟨h, h'⟩, γ, t, s, v, rfl⟩
  have w := add_mem ((k μ).1 h') v
  exact ⟨p, rfl, γ, t, _, w, by rw [← mulVec_mulVec, ← mulVec_mulVec, v159054 h v, v159054 m w, ← add_assoc, add_sub_cancel]⟩

theorem w524305 : 1 ∈ w382262 D μ₀ Γ := ⟨0, {0}, fun _ _ => 1, by
  simp only [Finset.mem_singleton, forall_eq, implies_true, and_true]
  exact ⟨analyticOn_const, by simp, by simp, by simp [w228282.w221971, v508012, dotProduct], fun _ _ _ => ⟨1, by simp⟩⟩, by simp⟩
theorem w336665 : ∀ F ∈ w382262 D μ₀ Γ, ∀ G ∈ w382262 D μ₀ Γ, F * G ∈ w382262 D μ₀ Γ := by
  classical
  rintro F ⟨k, s, f, f1, f2⟩ G ⟨l, t, g, g1, g2⟩
  refine ⟨k + l, (s ×ˢ t).image fun p => p.1 + p.2, fun χ B => ∑ p ∈ s ×ˢ t with p.1 + p.2 = χ, f p.1 B * g p.2 B,
    fun χ m => ⟨?_, ?_⟩, fun μ B h => ?_⟩
  · have q : ∀ p ∈ (s ×ˢ t).filter fun p => p.1 + p.2 = χ, w232148 D μ₀ Γ k p.1 (f p.1) ∧ w232148 D μ₀ Γ l p.2 (g p.2) ∧
        p.1 + p.2 = χ := fun p m => by
      rw [Finset.mem_filter, Finset.mem_product] at m
      exact ⟨(f1 _ m.1.1).1, (g1 _ m.1.2).1, m.2⟩
    beta_reduce
    generalize (s ×ˢ t).filter (fun p => p.1 + p.2 = χ) = T at q ⊢
    refine ⟨T.analyticOn_fun_sum fun p m => (q p m).1.holo.mul (q p m).2.1.holo, fun μ B h a b => ?_,
      fun γ a μ B h => Finset.sum_congr rfl fun p m => by rw [(q p m).1.inv γ a μ B h, (q p m).2.1.inv γ a μ B h],
      fun z a μ B h => ?_, fun μ B h => ?_⟩
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p m => by
        rw [pow_add, mul_mul_mul_comm, (q p m).1.wt μ B h a b, (q p m).2.1.wt μ B h a b]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p m => by
        rw [(q p m).1.index z a μ B h, (q p m).2.1.index z a μ B h, mul_mul_mul_comm, ← (q p m).2.2,
          show v508012 ℂ (p.1 + p.2) = v508012 ℂ p.1 + v508012 ℂ p.2 from funext fun _ => Rat.cast_add _ _, add_dotProduct]
        simp only [w228282.w221971, mul_add, exp_add]
    choose! C hC using fun p m => (q p m).1.bdd μ B h
    choose! C' hC' using fun p m => (q p m).2.1.bdd μ B h
    exact ⟨∑ p ∈ T, C p * C' p, fun a u => norm_sum_le_of_le _ fun p m => norm_mul_le_of_le (hC p m a u) (hC' p m a u)⟩
  · obtain ⟨p, a, rfl⟩ := Finset.mem_image.1 m
    refine Finset.forall_mem_image.2 fun q b x c => ?_
    rw [Finset.mem_product] at a b
    rw [add_dotProduct, add_dotProduct, (f1 _ a.1).2 _ b.1 x c, (g1 _ a.2).2 _ b.2 x c]
  rw [Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem _, Finset.sum_product' (f := fun a b => f a B * g b B),
    ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, f2 μ B h, g2 μ B h]

theorem w255345 : w753542 := ⟨fun z n D μ₀ Γ a b _ => w460306 (z n D μ₀ Γ a b), fun t z n D μ₀ Γ a b V μ v d => by
  obtain ⟨_, -, -, _, _, -, ⟨m, -⟩, -⟩ : (V ∩ w548916 D μ₀ μ).Nonempty := by_contra fun e =>
    v.2.1.elim fun p c => one_ne_zero (d 1 w524305 (fun p c => (e ⟨p, c⟩).elim) p c)
  have z := z n D μ₀ Γ a b μ m
  have t := t n D μ₀ a Γ μ m
  obtain ⟨f, k⟩ := w460306 z v
  by_contra e
  obtain ⟨F, f1, f2, w207706⟩ := v207764 w524305 w336665 v f fun Q q =>
    ⟨(z.1.2.2.1 Q q.1.1).1, fun l => e (t.1 V (l.antisymm q.1.2 ▸ q.1.1))⟩
  refine w207706 (d F f1 fun p c => ?_)
  obtain ⟨Q, q, l⟩ := k _ (t.2 p c.2) fun q ⟨_, u, w⟩ => (z.1.2.1 V v.1).subset ⟨_, u ▸ c.1, w⟩
  exact f2 Q q p (l ⟨p, rfl, w785338 p⟩)⟩

end w175273.w534748
