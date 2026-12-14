import P.M52151
import P.M52463

namespace w595962.v274497

open w242173.K w123946 w892023 Matrix w357067 w357067.w664428 w544855 v240081 v240081.w532961

namespace w845386

section
open w217432 v790910 w239205.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem w992906 {L : AddSubgroup (w811617 n)} (h : L ≤ w123946.w829584 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w123946.w829584 n, m • a ∈ L) : ∃ T l, w430761 L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ w123946.w829584 _, ∑ j, c j • w314679 j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : w811617 n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ w123946.w829584 _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := w790717 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : w811617 (w634662 n) →ₗ[ℚ] Fin 4 → w811617 n := LinearMap.pi fun i => w314679 (σ (.inl i))
  let q : w811617 (w634662 n) →ₗ[ℚ] Fin 4 → w811617 n := LinearMap.pi fun i => w314679 (σ (.inr i))
  have all : ∀ {P : w811617 n → Prop} {a : w811617 (w634662 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (w314679 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have w592866 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨v569708 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, w419095 a b = w949087 (p a) (p b) + w949087 (q a) (q b) := fun a b => by
    rw [w203326, ← σ.sum_comp, Fintype.sum_sum_type, w464977, w464977]
    rfl
  let r := q - w494798 A ∘ₗ p
  let L' : AddSubgroup (w811617 (w634662 n)) :=
    { carrier := {a | (∀ i, p a i ∈ w501971 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ w501971 L := fun a p b q => w165144 (h p) (h q)
  have low : ∀ a, (∀ i, w314679 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (w790733 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • w314679 i a ∈ w123946.w829584 n := fun a x =>
    all (P := fun y => m • y ∈ w123946.w829584 n) (fun i => w336209 k (x.1 i)) fun i => w336209 k (by
      have := add_mem (le (x.2 i)) (w790733 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : w430424 (M := ⊥) 1 m L' := ⟨m0, fun a => (w710608 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := w592866 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => w285992.2 fun i => map_nsmul (w314679 i) m a ▸ up a x i, fun g a a' x y => by
      have := w285992.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (w314679 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : w870640) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ w340002)) }
  obtain ⟨T, t₁, t₂⟩ := st.v469795
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (w314679 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - w494798 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, w996530]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, w706640, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, w706640]
      have hx : x ∈ w501971 L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, w996530] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (w336209 k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, w706640]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, w706640, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - w494798 A _ i = y (_ - w494798 A _ i)
  rw [map_sub, w996530, w996530, map_sum]
  simp only [map_zsmul]
  rfl

end

end w845386

open w845386 in
theorem w604386 : w556459 := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := w992906 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ w634662 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := w661076 fun _ : Fin 8 => X.w499241
  obtain ⟨W, w, lin⟩ : ∃ W, w421579 W ∧ w270328 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w716444 z.sp
    obtain ⟨-, s, w₂⟩ := w442675 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (v382633 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (w139339 w) (w139339 block)
  have back : w270328 _ W T.symm.toLinearMap := (s'.v957874 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.v957874 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (w314679 i ∘ₗ T.toLinearMap) ∘ₗ w039537 q.symm
  let ψ (i : Fin 8) := w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (w039537 q (T.symm a)) = w314679 i a :=
    congrArg (w314679 i) ((congrArg T (w536091 q.symm _)).trans (T.apply_symm_apply a))
  have w238639 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ w829584 _ := by
    simpa only [w536091] using w343051 q (z.low (w039537 q.symm a) o)
  have isometry (a b) : ∑ i, w419095 (φ i a) (φ i b) = w419095 a b :=
    ((w203326 _ _).symm.trans (z.sp _ _)).trans (w037596 q.symm a b)
  have reindex : w270328 (W.submatrix q q) W (w039537 q.symm) := by simpa using w889145 q.symm (W.submatrix q q)
  have down (i) : w270328 _ _ (φ i) := w387953 reindex (w387953 lin (w931678 i))
  have up (i) : w270328 _ _ (ψ i) := w387953 (w387953 (w977026 (W := fun _ : Fin 8 => X.Ω) i) back) (w889145 q W)
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (w314679 i (T (w039537 q.symm a))) = T (w039537 q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, v569708, w314679, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, w039537 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (w314679 i (T (w039537 q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, w536091]
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : w811617 (Fin g) ⧸ X.lattice) = (φ i a' : w811617 (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (v569708 x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := w480444 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (w829584 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := w736645 X z σ (w343051 q.symm o)
      refine ⟨w039537 q a', w343051 q m, fun i => (h i).trans ?_⟩
      change _ = ((w314679 i (T (w039537 q.symm (w039537 q a'))) : w811617 (Fin g)) : w811617 (Fin g) ⧸ X.lattice)
      rw [show w039537 q.symm (w039537 q a') = a' from w536091 q.symm a']
  have w938192 (σ) (a a' : w811617 (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : w811617 (Fin g)) = (l • φ i a' : w811617 (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (w343051 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.v576004 (w412487 q w) down isometry z.ne (fun a o i => z.up _ (w343051 q.symm o) i) σ
    (u := Φ σ) (w938192 σ)
  let Y : w544855 (8 * g) 1 Γ := ⟨W.submatrix q q, w829584 _, Φ, w412487 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  choose N w807948 hN using fun i : Fin 8 => w515976 X.w499241 (w412487 q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => w515976 (w412487 q w) X.w499241 down (Pi.single i 1)
  obtain ⟨Q, w600159, hQ⟩ := w515976 (w412487 q w) X.w499241 down d
  have hN' (i a) : N i (v382633 a) = v382633 (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (v382633 a) = v382633 (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (v382633 a) = v382633 ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (w807948 i).1, fun a o => low _ fun j => by
    rw [w238639]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : w811617 (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : w811617 (Fin g) ⧸ X.lattice)
      rw [w238639, w238639]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', w600159.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (w343051 q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (w343051 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : w811617 (Fin (8 * g))) : w811617 (Fin g)) : w811617 (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : w811617 (Fin g)) : w811617 (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : w811617 (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine w983094.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', w134848, w134848, ← isometry]
    simp [w238639, apply_ite, ite_apply, w475927]
  · have m := w343051 q.symm o
    change w039537 q.symm (w039537 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show w039537 q.symm (w039537 q _) = _ from w536091 q.symm _] at m)
  · refine w983094.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, w238639, smul_ite, smul_zero]
    ext <;> simp [v382633]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, w983094.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [v382633, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end w595962.v274497
