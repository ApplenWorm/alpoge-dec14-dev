import P.M97261
import P.M80337
import P.M03451
import P.M30304
import P.M35008
import P.M72755
import P.M01389
import P.M11443
import P.M57815

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A}

def w707904 (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (w811617 (Fin g))) :=
  Subalgebra.centralizer ℚ {y | w549993 Ω y}

theorem w490224 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) {u} : u ∈ w707904 Ω ↔ w900565 Ω u := by
  exact ⟨fun k => w326726 h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem w269095.v269580 (h : w269095 A X π) {G : AddSubgroup (v790910.w207321 A)} [Finite G] : w094256.v574918 (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := w363929 (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := w663529.w876982 a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def w497992 (π : w811617 (Fin g) →+ v790910.w207321 A) (σ : v419327 K) (u u' : End ℚ (w811617 (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : v419327 K} {u u' u'' v v' : End ℚ (w811617 (Fin g))} {N N' : ℕ}

theorem w497992.left (h : w497992 π σ u u' N) (n : ℕ) : w497992 π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem w497992.right (h : w497992 π σ u u' N) (n : ℕ) : w497992 π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem w497992.add (h : w497992 π σ u u' N) (k : w497992 π σ v v' N) : w497992 π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem w497992.mul (h : w497992 π σ u u' N) (k : w497992 π σ v v' N') : w497992 π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem w269095.w397491 (h : w269095 A X π) (σ : v419327 K) (a : w811617 (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.v269580 (G := ⊥)).full a
  refine (h.w069986 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem w269095.w354760 (h : w269095 A X π) (p : w497992 π σ u u' N) (q : w497992 π τ u' u'' N) : w497992 π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.w397491 σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem w269095.w555267 (h : w269095 A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : w497992 π σ u u' N) (q : w497992 π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ w829584 (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.w397491 σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := w363929 (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem w269095.w285500 (h : w269095 A X π) (u : End ℚ (w811617 (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := w876982 u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem w269095.w251294 (h : w269095 A X π) (l : u ∈ w707904 X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ w707904 X.Ω, w497992 π σ u u' N) ∧ ∃ S : Finset w340002, ∀ σ : v419327 K, (∀ z ∈ S, σ.1 z = z) →
      w497992 π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.v784864 h (ψ := N • u) ((w490224 X.w457948.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (w561542.w508911 p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.v957874 h (w561542.w985654 p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (w707904 X.Ω).smul_mem ((w490224 X.w457948.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem w269095.v089970 (h : w269095 A X π) : ∃ α : v419327 K →* (w707904 X.Ω ≃ₐ[ℚ] w707904 X.Ω), Finite α.range ∧
    ∀ σ (u : w707904 X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : w707904 X.Ω => h.w285500 u.1
  choose f m r using fun σ (u : w707904 X.Ω) => (h.w251294 u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : w707904 X.Ω} {N'} (n' : N' ≠ 0) (p : w497992 π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : w707904 X.Ω) = u' :=
    Subtype.ext (h.w555267 (n u) n' (r σ u) p)
  let F (σ) : w707904 X.Ω →+* w707904 X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : v419327 K →* w707904 X.Ω →ₐ[ℚ] w707904 X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (v419327 K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.w354760 ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (w707904 X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (w707904 X.Ω)
    choose S hS using fun i => (h.w251294 (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : v419327 K) (z : T) : w340002 := σ.1 z
    have w785716 : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => w201609.W.w700302.w625217 (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, w785716.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.w251294 (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end w357067.w664428

end
