import P.M97992
import P.M89956
import P.M54387
import P.M25006
import P.M32962
import P.M91470
import P.M00264

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w243304.w164232
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v159054 v836415 w015331 w524132 w605271)
open w234091 (w608540 w825642)
open w380013.K (w991203 w518282 w840396 w991288 w138600 w089934 w257436 w912113)
variable {D : w063846} {d M N p j r : ℕ} {α β : w427199 D.n ℚ} {γ : w473129 D.n} {v : v921748 p}
  {T : w534253} {o : w057085 T D} {m : T.w558391} {C : D.v410370} {g η : T.G} {A : Subgroup T.G}
theorem w229637 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) (w072722 : w399838.M.w909851 ℱ) {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {R} (z₀ : w399838.M.w269095 D c 𝔱 R) :
    w399838.M.w912200 (ℱ (ℱ R)) fun _ v => ∀ δ, w568236 v c 𝔱 δ → w847486 v.V δ ∧ w847486 v.V δ⁻¹ := by
  obtain ⟨e, w942729, he⟩ := w072722 D c 𝔱 R z₀
  have al := fun i j => w399838.M.w039467 (w942729 i j)
  have b := z₀.2.1
  have := w983202.v157470 z₀.1.1
  let E : w427199 D.n w340002 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap w340002 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap w340002 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap w340002 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • v337716 c ∈ v015092 𝔱 := Submodule.smul_mem _ _
    (L.w101330.2 fun φ => L.w990276.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine w399838.M.w770691 (w399838.M.w283471 (w399838.M.w858985 fun q : _ × _ => w399838.M.w152416 (w942729 q.1 q.2))
    (w399838.M.w858985 fun q : _ × _ => w399838.M.w152416 (c := (E⁻¹ q.1 q.2).1) (w983202.w543616 (E := of e) w942729 F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (w983202.m768693 R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (w626589 δ) (w302944 hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (w626589 δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (w827376 δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : w427199 D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, w626589 β *ᵥ e k = l • e k) → w847486 V β := fun β h x w790841 w484959 i => by
    obtain ⟨a, w691979, rfl⟩ : ∃ a : w295602 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap w340002 ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (w790841 t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • v337716 c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.w758509, smul_mulVec]; exact (congrArg _ (w484959 c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (w691979 k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, w951635 (w840396 hk)]
theorem w645299 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w785716 : w908667) (w072722 : w399838.M.w909851 ℱ) : w399838.M.w256755 (w399838.w733626 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, w654583, is, _, _⟩ := z₀.w570199
  have := w983202.v157470 z₀.sd.1
  refine ⟨fun r N U => ?_, w399838.M.w770691 (w399838.M.w336578 w983202 R D.n M0) fun p V hp _ al lt N j c => ⟨v024928 o (w589827 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    w419217 is M0 hp c, ?_, fun d η A' cd h l g a => w243659 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      w399838.M.w770691 (w399838.M.w283471 (w229637 w983202 w072722 b) (w399838.M.w401398 M0)) fun p V hp _ ⟨w492569, w335936⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := w779923 o (w851664 D r N) w814093 (fun _ _ => w180479) fun _ => w784421
    refine (w779923 o (w570568 r N U) ⟨w814093, by simp, by simp⟩ (fun α β h k => ⟨w180479 h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨w784421 h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((w929310 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (w929310 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, w929310 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (w929310 h.1.1.choose_spec x)
  · rintro rfl w466947 w269440
    have l := w419217 (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (v024928 o (w589827 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, w041592⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (v024928 o (w589827 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p w269440
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (w868153 is).1 g.2
    obtain ⟨e, e1, e2⟩ := v121985 hp (w722621 al w466947) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ w608540)
    exact e1 (w041592 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      w668241 (w784756 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = v024928 o (w589827 ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have w053395 := w419217 (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (w868153 is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := w785716 D d _ (v836415 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => w912113 (w654583.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, w468747, e, ← mulVec_mulVec, ← mulVec_mulVec, w004546 C (w912113 w654583 hγ)
      (w854009.1 (w827376 _ a ▸ w393532 (w991288 hk) (w854009.2 k))), mulVec_mulVec, w518282 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := v709014 w053395.1 w053395.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, w152863 w]⟩
  replace w : w210557 γ.1 = (o.mat δ)⁻¹ * w210557 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = w210557 κ.1 from w, ← w468747, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨w784756 hγ fun a b => ?_, (show w277309 γ.1 = _ from w) ▸
    w280227 hp.ne_zero hk (w492569 lt _ ty).1 (w492569 lt _ ty).2 (w361182 hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := w274327 hk
  obtain ⟨Z', z'⟩ := w274327 (w991288 hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := w380013.K.w096662 (show w210557 _ = w210557 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      w840396 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((w335936.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (w751940 hκ.1 t s).mul_left _).mul_right _
theorem w203908 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (ta : w701186.w193571) (h2 : w701186.w785010) (w663136 : w158891) (w159904 : w399838.M.w363655 ℱ S) (w553964 : w399838.M.w256755 ℱ S) : w399838.M.w828008 (w399838.w733626 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, w654583, is, _, _⟩ := z₀.w570199
  have := w983202.v157470 z₀.sd.1
  refine w399838.M.w770691 (w399838.M.w283471 (w159904 D C M T o m R z₀).2 (w553964 D C M T o m R z₀).2.1) fun p V _ _ ⟨w059037, w553964⟩ lt w583643 d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := w059037 lt
  obtain ⟨k, hk⟩ : ∃ k, w940399 D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := w779923 o (fun α => ∃ k, w940399 D D (d ^ k) α) ⟨0, w089934 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ w138600 u w⟩) fun _ => .imp fun _ => w991288
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have w292559 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, w718523⟩ := w553964 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, w899098, -⟩ := w553964 lt _ 0 (w292559.pow_left 2)
  have w368920 := al.elim (fun a => ta T m V p G A l (w899098 rfl (w619242 (w619242 a k) 2))) fun a => a _ A (w292559.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (w718523 _ η' A w292559 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (w718523 _ η'⁻¹ A w292559 (w468747 o.mat η' ▸ w991288 hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 w368920 w368920 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ w583643 _ _ _ hk a, fun a => ?_⟩
    have := w583643 _ _ _ (w991288 hk) a
    rwa [← w468747, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (w663136 T m V p G A l.1 l.2.1 w368920).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, w708764
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => w053239 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← w735624, show a * η' = η' * (η'⁻¹ * a * η') by group, w735624, w053239 m i _ (c₂ a u)]
end w581521.w243304.w164232
namespace w581521.w243304.w256058
open Matrix MvPowerSeries w581521.w397618 w581521.v169275
open w581521.w397618.w534253 hiding X ext
open w933418 (v921748 w940399 Eqv w014786 w524132 w277309 v083616 v159054 w015331 w605271 w151962 w488775 w265173 v527894 v025341)
variable {D : w063846} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : v921748 p} {y : w295602 D.n ℝ}
  {f f' : T.R}
theorem w795802 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w460962 : w399838.M.w828008 ℱ S) (al : w399838.M.w588762 ℱ S) {M R r} (z₀ : w399838.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    w399838.M.w053045 (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, w940399 D D (r ^ j) (o.mat η)) → w646443 m v.V Δ := by
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w809396 (w460962 _ _ _ _ o m R z₀)) (w399838.M.w251995 w983202 R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (w399838.M.w809396 (w399838.M.w663470 al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem w061834 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (lv : F.w249175) (w663136 : w158891) (w619267 : w147521) (w729256 : w252635) (w072722 : w909851) (al : w399838.M.w588762 ℱ S) (w845117 : w399838.M.w415626 ℱ S) (w159904 : w399838.M.w363655 ℱ S)
    (w176918 : w399838.M.w256755 ℱ S) (w460962 : w399838.M.w828008 ℱ S) (w613167 : w399838.M.w207121 ℱ S) (w697842 : w399838.M.w241131 ℱ S) (w895915 : w399838.M.w557007 ℱ S) : w399838.M.v692238 (w399838.w733626 ℱ) S := by
  intro D c 𝔱 R w007793 n n0 _
  have := w983202.v157470 w007793.1.1
  have w774495 := w007793.2.1
  have M0 : 0 < 3 * n := by omega
  have w654583 := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 (R := (ℱ R)) rfl (w399838.M.w899648 w007793.1) ⟨M0, w654583, w983202.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (w159904 _ _ _ _ o m _ z₀).1 _ (w072722 D c 𝔱 w774495).1 (w399838.M.w763140 w007793.2.2.1)
  have w949345 := xs.v343061
  obtain ⟨I, -⟩ := m.w729444 x
  refine w399838.M.w204748 (w399838.M.w531484 (w613167 D _ 𝔱 _ T o m _ w007793.up z₀) (w697842 D _ 𝔱 _ T o m _ w007793.up z₀)) fun r _ hr _ ⟨w384715, den⟩ => ?_
  have := w983202.v157470 (show 65536 ≤ r by omega)
  choose W _ _ _ w384715 using fun U : {U | w014786 (o.pr x) 𝔱 U} => w384715 U U.2 x rfl xs.up I
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w748473 w384715) (w399838.M.w531484 den (w795802 w983202 w460962 al z₀.up hr le_rfl))) (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w809396 (w159904 _ _ _ _ o m _ z₀).2)
    (w399838.M.w809396 (w176918 _ _ _ _ o m _ z₀).2.1)) (w399838.M.w531484 (w895915 D _ 𝔱 _ T o m _ w007793.up z₀) (w399838.M.w378871 xs.v749107))))
    fun p v hp ⟨⟨w384715, den, K⟩, ⟨⟨G, w059037, op, _, op'⟩, w553964⟩, w368920, w322294⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (w176918 _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl w322294
  have top : ∀ η ∈ Δ, w570568 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.w128633 D.mem (ext_iff_mulVec.2 fun z => by rw [L.w605519, L.w860166.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : w427199 D.n ℚ → Prop}, (∃ α, w570568 r (3 * n) U α ∧ Q α) → ∃ j α, w940399 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.w860166.2 fun x k => by rw [L.w605519, h x k, neg_zero]), e⟩
  have two : ∀ U, w014786 (o.pr x) 𝔱 U → ∀ A, v080436 m A → m.w862183 v.V A → ∀ O O', w956790 v o m A O → w956790 v o m A O' → (∃ y ∈ D.v460018 U (o.pr x), y ∈ O) →
      (∃ y ∈ D.v460018 U (o.pr x), y ∈ O') → ∃ α, w570568 r (3 * n) U α ∧ v159054 α (o.pr x) ∈ O ∧ v159054 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (w176918 _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := w955998 w059037 K w322294 w949345 h a ((w384715 ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := w955998 w059037 K w322294 w949345 h' a' ((w384715 ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := w684590 K w322294 b b' d d' fun t => by
      have i := (w663136 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (w384715 ⟨U, rk⟩).2 Δ j j' g f (w046100 bot_le b) f' (w046100 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (w384715 ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := w955998 w059037 K₀ w322294 w949345 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := w955998 w059037 K₀ w322294 w949345 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := w684590 K₀ w322294 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.w300491 v.V z → ⟨f, (w619267 T m _ p G).1.le b⟩ ∈ m.v657442 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (w729256 T m _ p G).1 f (w046100 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, w113447⟩ := G.2
      exact (w113447.w844389.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, w492209 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := w553964 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, w956790 v o m m.Γ O → w956790 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (w046100 l.2.1)
    exact (two U rk A l (w368920 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, w492209 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := w553964 M 0 cp
  have E := w368920 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := w955998 w059037 K₀ w322294 w949345 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := w684590 K₀ w322294 b b c c fun t => by
      have b := w046100 bot_le (mul_mem b b)
      have := (w729256 T m _ p G).1 _ b (((w729256 T m _ p G).2 Δ x K₀ (w159508 lv is g) w322294 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end w581521.w243304.w256058
namespace w581521.w030224.w125949
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 w581521.w243304.w256058
open w933418 (v921748 w940399 v261831 w015331 w605271)
variable {D : w063846} {p M N : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {T : w534253} {m : T.w558391} {𝔱 : w508236 D.n}
theorem w646459 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (ta : w719686) (div : w642110) (den : w277387) (w050328 : w243304.w701186.w193571) (w905775 : w399838.M.w790561 ℱ S) (nb : w399838.M.w375998 ℱ) (tor : w399838.M.w804198 ℱ)
    (gp : w399838.M.v508713 ℱ S) (w460962 : w399838.M.w828008 ℱ S) (w159904 : w399838.M.w363655 ℱ S) : w399838.M.w848704 (w399838.w733626 ℱ) S := by
  intro D 𝔱 ρ C M T o m R w398963 z₀
  obtain ⟨M0, w654583, is, _, _⟩ := z₀.w570199
  have := w983202.v157470 z₀.sd.1
  have on := w398963.1
  obtain ⟨d, x, _, d0, w322294, xs, h⟩ := w905775 D 𝔱 ρ C M T o m R w398963 z₀
  have r' := xs.v343061
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 w654583 is x w322294
  refine w399838.M.w204748 (gp D 𝔱 ρ C M T o m R w398963 z₀) fun r _ hr _ gp => ?_
  have := w983202.v157470 (show 65536 ≤ r by omega)
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w373280 (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (w398963.w774495 z₀.sd).up (Nat.mul_pos M0 d0) (w983202.mul _))) (w399838.M.w531484 (w399838.M.w251995 w983202 r D.n hr.pos) (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w378871 h)
      (w399838.M.w378871 (nb D 𝔱 ρ M R z₀.sd w398963 z₀.v836415))) (w399838.M.w809396 gp)) (w399838.M.w531484 (w399838.M.w809396 (w460962 D C M T o m R z₀)) (w399838.M.w809396 (w159904 D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, w374330, -, w059037, -⟩ Δ y w779923 w978985 w189535
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (w835507 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := w081567 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have w899098 : ∀ j, w899098 m m (δ j)⁻¹ ≤ p + 1 := fun j => (w822690.v453658 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (w150567 D) (mul_one _)
      (Commute.one_left _) (w715470 (by simp) (h' j)))
  have cr : ∀ j, w230289 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, w079641, w166225, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := w096560 m (δ j • x)
    have q := w395293 (m := m) t (δ j • x) i
    have q' := w395293 (m := m) (s j) (δ j • x) i
    rw [w166225] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, w899098 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation w079641⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← w001073]
    exact div_mem (r' _) (v343061 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ w779923 fun j => ⟨w715470 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have w807418 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((w779923 η).1 (le a)).1
    refine w374330 (fun _ α c k ⟨_, i⟩ => ?_) _ (w105710 hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : w933418.v159054 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (w059037 x').2 (w115587 cp x')) g w899098 fun j => ⟨(l j).1, w050328 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (w322294.trans w978985.symm)
  refine fun a va => w807418 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, w640040 pt w189535])
  rwa [T.w067924, mul_smul, inv_smul_smul] at this
end w581521.w030224.w125949
namespace w581521.w243304
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 w277309 v083616 v159054 v836415 w015331 w605271 w151962 w467740 w488775 w265173 w581013 w733139 w838313 v527894 v025341 w396890)
theorem w564903 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w525067 : w256031) (hRA : w379299) (w333706 : w909851) (w181178 : w873909) (w775401 : w399838.M.w804198 ℱ) (w892917 : w399838.M.w240465 ℱ S) (w019052 : w399838.M.w363655 ℱ S)
    (w448662 : w399838.M.w453791 ℱ) (w857084 : w399838.M.w256755 ℱ S) (w077450 : w399838.M.w220669 ℱ S) (w646464 : w399838.M.w241131 ℱ S) : w399838.M.w557007 (w399838.w733626 ℱ) S := by
  intro D c 𝔱 M T o m R w007793 z₀
  have := w983202.v157470 w007793.1.1
  have w886819 := w007793.2.1
  obtain ⟨r, -, hr, -, l, w115381⟩ := w448662.ex (w646464 D c 𝔱 M T o m R w007793 z₀) (ℱ R)
  have := w983202.mono l
  have w562043 := w892917 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r w007793.up (w077450 D _ c 𝔱 R rfl w007793).up hr (by omega) w115381.up
  obtain ⟨x, hxc, xs⟩ := (w019052 D _ M T o m R z₀).1 c (w333706 D c 𝔱 w886819).1 w007793.2.2.1
  have hxQ := xs.v343061
  have w190810 := (w181178 D c 𝔱 w886819).1
  have hL := w857084 D _ M T o m R z₀
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 w562043 (w775401 D c 𝔱 3 R w007793 three_pos (by omega))) (w399838.M.w575378
    (w399838.M.w675419 (w019052 D _ M T o m R z₀).2 (w399838.M.w675419 hL.2.1 (w399838.M.w675419 (hL.2.2 c 𝔱 w007793) (w399838.M.w736680 xs.v749107)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, w667311, w491648, w167635⟩ N j A hN hA
  obtain ⟨δ', w472162⟩ := ht _ w190810
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := w472162.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (w525067 T m v.V p hgd.1 x).1 w167635
  obtain ⟨s, Φ, w816854, -⟩ := hb δ x I τ w472162 hxc hxQ hτ
  obtain ⟨A', hA', w980278, -⟩ := w667311 N j hN
  have w732227 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst w732227
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A w816854 w980278 (w491648 N j A δ hN hA w472162)
end w581521.w243304
namespace w581521.w243304
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv v261831 w524132 w277309 v159054 w605271)
theorem w282855 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w525067 : w256031) (w372676 : w064820) (al : w399838.M.w588762 ℱ S) (w892917 : w399838.M.w240465 ℱ S) (w019052 : w399838.M.w363655 ℱ S) (w448662 : w399838.M.w453791 ℱ)
    (w857084 : w399838.M.w256755 ℱ S) (w077450 : w399838.M.w220669 ℱ S) (w531087 : w399838.M.w828008 ℱ S) (w646464 : w399838.M.w241131 ℱ S) (w659967 : w399838.M.w557007 ℱ S) (w673660 : w399838.M.w701698 ℱ S) : w399838.M.w053719 (w399838.w733626 ℱ) S := by
  intro D 𝔱 T o m x R w007793 z₀ xs m₀ hm₀ w222759
  have := w983202.v157470 w007793.1.1
  have hxQ := xs.v343061
  have w660735 := w673660 D _ 𝔱 R w007793 m₀ hm₀ w222759
  obtain ⟨r, -, hr, _, l, w612204, w378662⟩ := w448662.ex (w399838.M.w531484 w660735.2 (w646464 D _ 𝔱 3 T o m R w007793 z₀)) (ℱ R)
  have := w983202.mono l
  have := w983202.mul R (a := 3) (c := m₀)
  have w562043 := w892917 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r w007793.up (w077450 D _ _ 𝔱 R rfl w007793).up hr (by omega) w378662.up
  have hL := w857084 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := w399838.M.w978375 (b := w399838.w733626 ℱ R) (w399838.M.w531484 w612204 (w399838.M.w531484 w562043 (w399838.M.w531484 (w659967 D _ 𝔱 3 T o m R w007793 z₀) w378662)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), w399838.M.w423463 (w399838.M.w675419 hR (w399838.M.w675419 w660735.1 (w399838.M.w675419 (w019052 D _ 3 T o m R z₀).2
    (w399838.M.w675419 hL.2.1 (w399838.M.w675419 (w531087 D _ 3 T o m R z₀) (w399838.M.w675419 (w399838.M.w663470 al rfl w007793.1) (w399838.M.w675419 (w399838.M.w736680 xs.v749107) (w399838.M.w782594 r)))))))) ?_⟩
  rintro p v hp ⟨w666257, hunr, ⟨hgd, w071935, -⟩, w667311, hkp, w789970, w167635, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := w666257 h1
  have w083031 : w568236 v (o.pr x) 𝔱 δ' := w697180 hS2.w698839
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := w083031.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (w525067 T m v.V p hgd x).1 w167635
  obtain ⟨s, Φ, w816854, -⟩ := hb δ x I τ w083031 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, w816854⟩, ?_⟩⟩
  · intro M' A hM' w691307 w378092
    obtain ⟨A', hA', w980278, -⟩ := w667311 M' 0 hM'
    refine w372676 T m v.V p hgd A A' w980278 (he M' 0 A' hM' hA') (fun g hg => ?_) w691307
    obtain ⟨γ, hγ, w167722⟩ := (hA' g).1 hg
    exact w378092 g γ (w066196 3 M' hγ.1) w167722
  · intro d g hd w119781
    exact (hkp w789970 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g w119781 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := w789970 d _ _ hdk ((w071935 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (w071935 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl w167635⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, w685836 hq⟩
    rw [pow_succ]
    exact w984192 hj hr.pos
end w581521.w243304
namespace w581521.w243304.w669762
open w581521.v974137.T
theorem w194392 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w302158 : w399838.M.w243879 ℱ) (nm : w399838.M.w050441 ℱ S) (w767693 : w399838.M.w142180 ℱ S) : w399838.M.w248785 (w399838.w733626 ℱ) S := by
  classical
  intro D R s₀ w996693
  have := w983202.v157470 s₀.1
  obtain ⟨𝔱, b⟩ := (w302158 D R s₀).2 w996693
  have h := fun p (hp : Nat.Prime p) n => (w767693 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have w314287 := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := w983202.v236714 (ℱ (ℱ R)) le_rfl
  have := w983202.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have w079641 := (nm D _ R rfl s₀ 3 w399838.M.w043570).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h w314287 l1
  generalize S.C D = C at h w079641 ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨w512593, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have w246440 : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, w575353, w744003, w484899⟩ := w225675 k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [w246440]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [w246440, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp w512593) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos w314287 w575353, ?_, fun N q O σ u N' q' nd al lt w711549 _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 w314287.ne') (Nat.cast_ne_zero.2 w575353.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 w575353) w744003).trans_eq ?_)).trans (w375114 _ _ _ w512593)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have w457948 := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => w427006 O F _ (fun i => (hs i).2.1)
    (by rw [← w246440]; exact w484899 O (w290551 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (w457948.ne y hi.1)
  obtain ⟨T, t, w317680⟩ := w457948.w344779 y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => w711549 x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (w566179 O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 w317680 j m))⟩ mk).1
end w581521.w243304.w669762
