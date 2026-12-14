import P.M60607
import P.M86570
import P.M59455

namespace w595962.v240081

open w242173.K w123946 w892023 Matrix w357067 w357067.w664428 w544855

namespace w532961

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w629563 {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem w404133 {L : AddSubgroup (w811617 (Fin g))} (u : AddMonoid.End (w811617 (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), ∀ x, N • x ∈ w829584 (Fin g) →
      ((y x : w811617 (Fin g)) : w811617 (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : w811617 (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : w811617 (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : w811617 (Fin g)) : w811617 (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : w811617 (Fin g)) : w811617 (Fin g) ⧸ L))
  let y : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := w663529.w230604.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (w246012 N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem w638917 (X : w544855 g k Γ) {x : w811617 (Fin g)} (hx : w015127 X.lattice x) : k • x ∈ w829584 (Fin g) :=
  w308471 fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [w944183, w545593, ← w436927, hz]
    push_cast
    ring⟩

theorem w197532 (X : w544855 g k Γ) (σ : Γ) {x x' : w811617 (Fin g)} (hx : w015127 X.lattice x)
    (e : X.action σ (x : w811617 (Fin g) ⧸ X.lattice) = x') : w015127 X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (w638917 X hx)
  obtain ⟨b, hb, hb'⟩ := X.w351678 σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [w246012 n₀]; exact hc)
  have cancel (v : w811617 (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact w246012 m₀ v
  have ha : w492574 (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [w492574, cancel, cancel, e]
  have key := X.w594212 n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : w419095 ((2 * (k * k)) • x) b = 2 * z := by
    rw [w545593, ← hz, w436927]
    push_cast
    ring
  have h₃ : w419095 ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * w419095 x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [w545593, w295747]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact w047628.w158689 z, map_one] at key
  obtain ⟨z', hz'⟩ := w629563 key.symm
  exact ⟨z', by linarith⟩

theorem w736645 (X : w544855 g k Γ) {T : w811617 (w634662 (Fin g)) ≃ₗ[ℚ] w811617 (w634662 (Fin g))} {l : ℕ}
    (z : w430761 X.lattice T l) (σ : Γ) {a : w811617 (w634662 (Fin g))} (ha : a ∈ w829584 _) : ∃ a' ∈ w829584 _, ∀ i,
      X.action σ (w314679 i (T a) : w811617 (Fin g) ⧸ X.lattice) = (w314679 i (T a') : w811617 (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := w404133 (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ w829584 _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine w197532 X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (w638917 X hx) _
  · rw [T.apply_symm_apply, w592463]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end w532961

open w532961 in
theorem w946735 : w532961 := by
  intro g k Γ X
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := w231920 X.le X.ne_zero X.exponent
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
  obtain ⟨N, w807948, hN⟩ := w515976 X.w499241 (w412487 q w) up (Pi.single i₀ 1)
  obtain ⟨Q, w600159, hQ⟩ := w515976 (w412487 q w) X.w499241 down d
  have hN' (a) : N (v382633 a) = v382633 (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (v382633 a) = v382633 ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', w807948.1, fun a o => low _ fun i => by
    rw [w238639]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : w811617 (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : w811617 (Fin g) ⧸ X.lattice)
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
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine w983094.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', w134848, w134848, ← isometry]
    simp [w238639, apply_ite, ite_apply, w475927]
  · have m := retract _ (w343051 q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [w238639, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • w314679 j (T (w039537 q.symm (ψ i₀ a))) = a from e] at m
  · refine w983094.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, w238639, d₁, -zsmul_eq_mul]

end w595962.v240081
