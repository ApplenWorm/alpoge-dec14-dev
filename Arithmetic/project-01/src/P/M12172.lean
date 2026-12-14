import P.M71521
import P.M32568
import P.M96300
import P.M92043
import P.M82119
import P.M98801

namespace w595962

open w242173.K w242173.K.w561525 Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def w170456 (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (w213331 g).comap T.toAddMonoidHom

theorem w824545 {a : V (Fin c)} : a ∈ w170456 T ↔ ∃ l, T a = w502884 l :=
  exists_congr fun _ => eq_comm

namespace w825309

theorem w549252 (h : w825309 Ω Ω' T) : w170456 T ≤ w213331 c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem w403075 (h : w825309 Ω Ω' T) (he : w780547 Ω e) (δ₀ : δ ≠ 0)
    (w129731 : ∀ l, ∃ l', δ • e (w502884 l) = w502884 l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • w502884 l ∈ w170456 T) ∧ ∀ b ∈ w489908 (w170456 T), ∃ l, T b = e (w502884 l) := by
  let D := ((w213331 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = w502884 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (w129731 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : w101243 D x) : δ • x ∈ w170456 T := by
    refine w824545.2 (w376303 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • w502884 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, w542873] at hn
    rw [w129431, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, w370283, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ w319795 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := w039523 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, w542873] at hn ⊢
    rw [w129431, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem w261796 (w976298 : w421579 Ω) (h : w825309 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • w502884 l ∈ w170456 T) (L : (w529675 (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (w100696 c N * (w213331 c).relIndex (w489908 (w170456 T))) ∧
      ∀ a, eval (L (v779970 N Ω (T a))) Q = 0 := by
  have J₀ := (w379060 δ₀ h.w549252 exponent).1
  obtain ⟨R, hR, hi⟩ := v834990.w909738 (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (w213331 c).relIndex (w489908 (w170456 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [w100696, mul_assoc]
  refine v834990.w301379 (fun a => L (v779970 N Ω (T a))) hR hi fun hi => ?_
  have form (u) := w884518.eval (N := N) (Ω := Ω) (x := fun a => L (v779970 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (v779970 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => v779970 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => w884518.add) w884518.v665726 fun b _ =>
      (w884518.const _).mul (w727009 w976298 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := w099743 h.w499241 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.w549252 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using w750543.v227210 h.w499241 (α := Unit) (fun _ => w976298) (fun _ => (form u).w499379)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := w824545.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [v159054, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem w920359 (w976298 : w421579 Ω) (h : w825309 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • w502884 l ∈ w170456 T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, w884518 N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : w170456 T ≤ H)
    (finite : (w170456 T).relIndex H ≠ 0) : (w170456 T).relIndex H ≤
      w100696 c N * (w213331 c).relIndex (w489908 (w170456 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.w597433 w976298 hN N₀ δ₀ fun l => w824545.1 (exponent l)
  obtain ⟨P, hP⟩ := h.w499241.w867373
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (w443008 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = w170456 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, w824545,
      smul_right_inj N₁]
  have w069986 (z) : ∃ a, z = w443008 Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (w170456 T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.v728609 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ v779970 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.w261796 w976298 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, w310208 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨κ, w568087, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right w568087]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := w976298.v814383 hN N₀ (F := F) (by simpa using (hS F hF).w499379) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ v779970 N Ω a := hs.trans (funext fun a => by simp [dotProduct, w791820 w976298])
    exact k s hF

end w825309

theorem w107566 : w900959 := by
  intro g N Ω H S w976298 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).w499379.v887515 continuous_const
  have period (l) : (N : ℝ) • w502884 l ∈ H := (hH _).2 fun F hF => by
    simpa [v159054, w714227, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v w573381 t => (smul_smul t s v).symm ▸ w573381 _ }
  obtain ⟨e, he, hW⟩ := w432881 w976298 W fun v w573381 w hw t => (hH _).2 fun F hF =>
    w750543.w023778 (hS F hF).w499379 hw (fun s => (hH _).1 (w573381 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (w502884 l - e (w502884 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.w625975 fun K hK => by
    refine ((w768229 (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v w573381 => ((hW v).2 fun t => (w573381 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (w573381 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have w129731 (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (w502884 l) = w502884 l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [w240570, w586524, w586524, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.v777765.w021899 w976298 δ₀ w129731
  obtain ⟨exponent, dual⟩ := hT.w403075 he.v777765 δ₀ w129731 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : w170456 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := w929257 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v w573381 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using w573381 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, w129431, w313575, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.w920359 w976298 hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := w379060 δ₀ hT.w549252 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (w170456 T).relIndex H' ≤ w100696 g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold w100696
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := w824545.1 (nsmul_mem ((w170456 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end w595962
