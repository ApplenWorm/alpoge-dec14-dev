import P.M79691
import P.M74122
import P.M20678
import P.M27327
import P.M87801
set_option autoImplicit false
namespace v805736.w446365
open Matrix Complex Set v805736.w693728 v805736.w473844 v805736.w876214 v805736.w199456 v805736.w418758
open w810138 (w300491 v460876 w467740 Lie w529675 v232593 w499241 v089970 den w006465 w814753 w344779 v460018 w496948 w816164 w429824 w666576 v439092)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (w467740 g)} {f : w300491 g → ℂ} {𝒯 : Finset (Finset (w529675 g M))}

theorem v481606 (δ γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) :
    (den (δ * γ).1 τ).det = (den δ.1 (v089970 γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((w810138.w465531 g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem w330723 (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : (den γ.1 τ).det ≠ 0 := (((w810138.w465531 g).2.1 γ).2 τ h).1
theorem w982918 (d : w194980 𝔥 a j w) (δ γ : G) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem w804985 (d : w194980 𝔥 a j w) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : j 1 τ ^ 2 = (den (1 : w467740 g).1 τ).det ^ (2 * w) := by
  have e1 := w982918 d 1 1 h
  have e2 := v481606 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, v834731] at e2
  rw [(mul_eq_right₀ (w452934 d 1 h)).1 e1.symm, (mul_eq_right₀ (w330723 1 h.1)).1 e2.symm, one_pow, one_pow]
def w798662 (d : w194980 𝔥 a j w) : Subgroup (G × w467740 g) where
  carrier := {p | ∀ σ ∈ v232593 𝔥, a p.1 σ = v089970 p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨w747348, w583709⟩ := hp _ (w222501 d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, w487337 d _ _ t, w982918 d _ _ t, w963817 _ _ t.1, v481606 _ _ t.1, mul_pow, mul_pow,
      w747348, w583709, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans v834731.symm, w804985 d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := w222501 d p.1⁻¹ t
    obtain ⟨w747348, w583709⟩ := hp _ m
    have e : a p.1⁻¹ σ = v089970 (p.2⁻¹).1 σ := by rw [← w199456.w674475 p.2 m.1, ← w747348, w642744 d _ t]
    have e1 := w804985 d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, w982918 d _ _ t, v481606 _ _ t.1, mul_pow, mul_pow, w583709, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (w330723 _ m.1)) e1⟩
theorem v498322 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem w937960 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : w194980 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (w467740 g)) : Prop where
  w831843 : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ w006465 g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ w798662 d
  w807418 : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ w798662 d
  cof : ∀ W ⊆ v232593 𝔥, W.Nonempty → w415338 M W (Δ ⊓ v959090 W)
theorem v918387 (S : v568754 𝔥 a j w G₀ M 𝒯) (w379032 : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.w996675 M Λ₀ Δ := by
  let p := (MonoidHom.fst G (w467740 g)).comp (w798662 S.w996675).subtype
  let q := (MonoidHom.snd G (w467740 g)).comp (w798662 S.w996675).subtype
  have s := w937960 q _ (w810138.w146316 g M 𝒯 S.w441847).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((w006465 g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (v498322 p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((w006465 g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((w006465 g M).comap q).map p).normalCore_le
  have := w937960 p _ f2
  have w872992 : (((Λ ⊓ ((w006465 g M).comap q).map p).normalCore.comap p ⊓ (w006465 g M).comap q).map q) ≤ w006465 g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, w872992, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans w872992, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (v498322 q _ inferInstance) fun z => (w947354 S.w441847 W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem w841488 (H : w190024.w947202) : w444670 g := fun γ _ h => (w190024.w378406 H.ac γ h).2.2
theorem v485831 (H : w190024.w947202) (l : w816164 g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ w006465 g M, ∀ τ ∈ w499241 g, ∀ s : ℂ,
    w814753 M (v089970 δ.1 τ) = s • w814753 M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : w190024.w947202) (l : w816164 g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ w499241 g, 1 ≤ B * ‖w814753 M τ‖ ^ 2 * o153732 τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, w858269, hB⟩ := w190024.w296050 (g := g) H.w886459 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.w550863 g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have w747348 := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have w583709 : o153732 (v089970 γ.1 τ) * ‖(den γ.1 τ).det‖ = o153732 τ := (v569334 (w841488 H) ⊤).w887069 ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨w462446, w810668⟩ := w003788 r.1
  have w623347 := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq w810668.symm) w858269.le)
  have w355749 : 1 ≤ (1 + B) * o153732 (v089970 γ.1 τ) := by
    by_contra z
    have := mul_pos w858269 w462446
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at w747348
  rw [← w583709, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul w355749 w747348 (by positivity) (by positivity)).trans_eq (by ring))
theorem w926121 (H : w190024.w947202) (l : w816164 g M 𝒯) (le : Δ ≤ w006465 g M) (h : w441095 Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ w543006 (w499241 g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := v485831 H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).w499379, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (w003788 t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem w665324 {W W' : Set (w300491 g)} {Δ' : Subgroup (w467740 g)} (h : w543006 W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    w543006 W' Δ' M k f :=
  ⟨h.w499379.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem w678050 (H : w190024.w947202) (S : v568754 𝔥 a j w G₀ M 𝒯) (P : Pair S.w996675 M Λ Δ) (h : w543006 (w499241 g) Δ M k f)
    {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (w344779 M T τ * f τ) ^ n) ∈ w382262 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := v485831 H S.w441847
  obtain ⟨st, -, -, -, -, -, -, w975834⟩ := H.a2 g M 𝒯 S.w441847
  have ch : w429824 M (4 ^ g) (w344779 M T) := by
    convert w975834 _ _ (w190024.w338197 S.w441847 hT) using 1
    funext τ
    simp [w344779]
  have v := w042044 (w000241 subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := w190024.v818318 H S (w985584 1)
  obtain ⟨K, hK⟩ := w190024.w697568 δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have w579066 := S.w996675.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.w499379.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = v089970 d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have w694113 : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (w199456.w893910 d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, w694113]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := v009412 t
    have w747348 := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have w583709 := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have w462446 : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have w810668 : ‖w344779 M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (w344779 M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right w747348 (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖w814753 M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w462446 w583709 (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) w810668 _)
    generalize ‖w344779 M T τ * f τ‖ = z
    ring

theorem w573453 (hF : w666576) (H : w190024.w947202) (S : v568754 𝔥 a j w G₀ M 𝒯) (P : Pair S.w996675 M Λ Δ) {𝔩 : Lie g} {τ₀ : w300491 g}
    (hN : w496948 𝔩 τ₀) (hW : v460018 𝔩 τ₀ ⊆ v232593 𝔥) : w989219 (v232593 𝔥) (w382262 𝔥 a j w Λ) (v609327 a Λ (v460018 𝔩 τ₀)) := by
  have d := S.w996675
  have t₀ : τ₀ ∈ v460018 𝔩 τ₀ := (w810138.w504161 g 𝔩 τ₀ hN).1
  have w833695 := w997941 (w714120 d Λ) hW
  refine ⟨w278335.2 ⟨w212374 (w714120 d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, w833695 t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.w441847
    obtain ⟨T, hT, hq'⟩ := bs.w344779 q hq.1
    obtain ⟨k, f, f1, f2, w207706⟩ := v709014 (w841488 H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, v089970 δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (w222501 d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := w926121 H S.w441847 P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := v169393 hF S.w441847 hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => w665324 u (fun _ v => v.1) inf_le_left) (Sum.elim (w814753 M q) fun _ => f q ^ e) (fun R hR => by
        set B : w529675 g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : w529675 g M ⊕ Unit → w300491 g → ℂ := Sum.elim (fun i τ => w814753 M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, w543006 (w499241 g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [w000241 subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.w441847).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have w702372 : ∀ τ ∈ v460018 𝔩 τ₀, v532100 B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (w700977 B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : v532100 B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := w678050 H S P (w617498 hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [w702372 τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have w079641 := w700977 B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (w814753 M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at w079641
        exact w079641.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have w816711 : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, w930011, w196474⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, w780643⟩ := S.sep δ w930011 σ m (w196474 ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, w196474, ← (w780643 σ m).1, ← w487337 d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, w704652, w113818⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (w330723 β hσ.1)) w816711 ((f1.inv β w704652 σ hσ.1).symm.trans
      (w207706 _ ⟨⟨γ, e1.trans (w113818 σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.w807418 δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [w487337 d _ _ m, ((w113818 σ m).1.trans e'.symm).trans (v2 q hq).1.symm, w570534 d _ hq]⟩
  · have k : ∀ Y, v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) Y → ¬ v609327 a Λ (v460018 𝔩 τ₀) ⊆ Y → ∃ f, w750543 (v232593 𝔥) f ∧
        (∃ x ∈ v460018 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, w207706⟩ := (w278335.1 y).2 x (hW t) fun c => n (w625660 d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, w207706⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, w207706⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', w611070, ⟨x', t', w189500⟩, w043475⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := w810138.w079355 g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.w373349.ge t
    obtain ⟨p', hp', rfl⟩ := c.w373349.ge t'
    exact ((w810138.w701404 _ D _ c.op c.conv (w365057 c (u := f) (f1.mono fun _ v => hW v))).2 _
      (w365057 c (u := f') (w611070.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (w833695 (c.w373349.le ⟨x, v, rfl⟩))).imp (w207706 _) (w043475 _))).elim (fun v => f2 (v p hp)) fun v => w189500 (v p' hp')

end v805736.w446365
