import P.M25323
import P.M30746
set_option autoImplicit false
noncomputable section
namespace w740347.w821864
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule Finset
namespace w915899
open w196953.w915899
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* w452652 W := IsLocalRing.residue W
theorem w888401 (h : a ∈ W) : w398963 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem w485818 (h : a ∈ W) (h' : b ∈ W) : w398963 W (a * b) = w398963 W a * w398963 W b := by
  rw [w888401 h, w888401 h', w888401 (mul_mem h h'), ← map_mul]; rfl
theorem w499298 : w398963 W 1 = 1 := (w888401 (one_mem W)).trans (map_one (ρ W))
theorem w606341 (h : a ∈ W) (n : ℕ) : w398963 W (a ^ n) = w398963 W a ^ n := by rw [w888401 h, w888401 (pow_mem h n), ← map_pow]; rfl
theorem w463196 (h : ∀ i, f i ∈ W) : w398963 W (∑ i, f i) = ∑ i, w398963 W (f i) := by
  rw [sum_congr rfl fun i _ => w888401 (h i), ← map_sum, w888401 (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem w364730 (h : ∀ i, f i ∈ W) : w398963 W (∏ i, f i) = ∏ i, w398963 W (f i) := by
  rw [prod_congr rfl fun i _ => w888401 (h i), ← map_prod, w888401 (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem w040178 (x : w452652 W) : ∃ a ∈ W, w398963 W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (w888401 a.2).trans e⟩
theorem w693541 (h : ∀ i, f i ∈ W) (N : ℕ) : w398963 W '' v005914 f N = v005914 (w398963 W ∘ f) N := by
  rw [v005914, Set.image_image]
  exact Set.image_congr fun α _ => (w364730 fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => w606341 (h i) _)
theorem w055819 [Algebra 𝕜 L] [w682062 𝕜 L] [Algebra 𝕜 K] (φ : K →ₐ[𝕜] L) (f : ι → K)
    (h : ∀ a, φ a ∈ IntermediateField.adjoin 𝕜 (Set.range (φ ∘ f))) : w682062 𝕜 K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map 𝕜 _ φ).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (w682062.reg (φ a) (g.algHom φ))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.commutes q).trans e)⟩ }
end w915899
open w915899 w196953.w915899
theorem v748064 (w537204 : w705646 𝕜) (w595857 : w972588 𝕜) : w538605 𝕜 := by
  intro W R L σ _ _ _ _ _ z D s G I H fr s0 w605166 w279730
  obtain ⟨K, _, _, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (_ : Algebra 𝕜 K) (_ : IsScalarTower 𝕜 K L)
      (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin 𝕜 (Set.range z) :=
    ⟨IntermediateField.adjoin 𝕜 (Set.range z), _, _, _, inferInstance, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := w055819 (IsScalarTower.toAlgHom 𝕜 K L) y (hy ▸ hK :)
  have := w055819 (Algebra.ofId 𝕜 L) (0 : σ → 𝕜) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := v757872 (k := K) (L := L)
  obtain ⟨U, fU, u1, w780697, w991243, u4⟩ : ∃ U : Submodule 𝕜 L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span 𝕜 (insert 1 (Set.range m ∪ Set.range m')), (w605166.sup (fg_finset_sup I H fun r _ => w279730 r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((Algebra.linearMap K L ∘ₗ
    Algebra.trace K L).restrictScalars 𝕜)) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q 𝕜 z (e * 3) * U).map (LinearMap.mulLeft 𝕜 (d⁻¹ ^ 3)), ((fg_span (w177285 _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := w537204 W R 𝕜 L
  unfold w767388
  filter_upwards [a1, (w537204 W R K L).1, (w595857 W R K L).1 fd, a3 _ (w177285 z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ w727035 from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, w915672, _⟩ w747348 w583709 wz w965897 wd w454638 hp o' C hC j r hr q g hg
  obtain ⟨w462446, w810668⟩ := @w747348 o
  have : FiniteDimensional (w452652 (W K p)) (w452652 (W L p)) := Module.finite_of_finrank_pos (w462446 ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (w398963 (W L p) a)) = w398963 _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.w221899.1.ge (w810668 a h).1, (congrArg o.β (w810668 a h).2).trans (o.w221899.2 _)⟩
  have w841755 : ∀ {V : Submodule 𝕜 L} {x}, x ∈ V → w398963 _ x ∈ w199037 (W 𝕜 p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have w097175 : ∀ {V : Submodule 𝕜 L}, V ≤ U → w199037 (W 𝕜 p) (W L p) V ≤ w199037 _ _ U := fun h => span_mono (Set.image_mono h)
  have := v537254 (τ := o.β.toAddMonoidHom.comp (Algebra.trace (w452652 (W K p)) (w452652 (W L p))).toAddMonoidHom) (d := w398963 _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (w881258 hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.w221899.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := w398963 _ ∘ m) (m' := w398963 _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := w040178 x
      have t := fun l => t0 _ (mul_mem (w965897 l).1 h)
      refine ((congrArg _ (du x)).trans (w463196 fun l => mul_mem (t l).1 (w965897 l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [w485818 (t l).1 (w965897 l).2, ← (t l).2, w485818 (w965897 l).1 h]; rfl)
    (w499298 (W := W L p) ▸ w841755 w991243) (fun l => ⟨w841755 (u4 l).1, w841755 (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← w485818 w' w'', ← w485818 w (mul_mem w' w''), Q, ← w693541 wz, ← w583709.1]
      have := w841755 (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [w485818 wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (w097175 u1) j) (w097175 (w780697 r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q 𝕜 z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← w693541 wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q 𝕜 z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact w485818 w w' ▸ w841755 (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (w485818 (pow_mem w454638 3) w).trans (by
    rw [v, w606341 w454638, ← mul_assoc, ← mul_pow, ← w485818 w454638 wd, inv_mul_cancel₀ d0, w499298, one_pow, one_mul])⟩
end w740347.w821864
