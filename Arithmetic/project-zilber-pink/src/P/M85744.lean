import P.M22062

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : w529675 m} {τ : w213904 T}

theorem w664255 (x : T.X) : ∃ ε, w544874 x ε ∧ ∀ j f, T.v593690 j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.w868153 f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [w858263, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [w929262 h, Polynomial.derivative_monomial]⟩
theorem w756643 (G : w161820 m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (w357546 : w889322 p r x s δ Φ φ) (c : w082618 m V x I τ) {j : ℕ}
    (d : T.v593690 j f) (i : w387077 V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, w544874 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, w823203⟩ := w357546.tg
  obtain ⟨ε, e1, e2⟩ := w664255 x
  obtain ⟨_, _, _, -, w113447⟩ := G.2
  have w575353 : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have w337609 : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.w617143 i), Nat.cast_one, mul_one]
  have w322887 : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(w357546.pf j).pb, (w357546.pf j).pb, T.w067924, smul_smul, mul_comm (s j), mul_smul]
      exact m.w617143 i t _, (w357546.pf j).pb, (w357546.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have w857491 : ∀ a, w544874 x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (w096400 (w357546.pf j) c ((w357546.fix.2 j).1.symm ▸ w357546.fix.1) (w470140 m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : w544874 x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : w387077 V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (w380100 G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (w107538 G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (w337609 _).symm ▸ c.1.1 _
  have w253539 : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [v674267, mul_left_comm, map_mul (T.ev x), ← w337609]
    exact w702315 o (m.w321603 c.1.1 _ (mul_mem (m.w583846 V a) (v904923 G I))))
  refine (v957874 V V.toSubring (residue V) (fun a => (w575353 a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (w823203 j i).2.trans (if_neg o.symm))
    (fun j => ((w823203 j j).2.trans (if_pos rfl)).trans_lt w113447.w420516.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => w253539 ((w575353 _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (w096400 (w357546.pf j) c ((w357546.fix.2 j).1.symm ▸ w357546.fix.1) (w470140 m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((w322887 j _).trans (w337609 _).symm))))) (fun o => n fun b => (w575353 _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((w575353 _).2 ((congrArg _ (e2 j f d)).trans_lt (w702315 z (natCast_mem V j)))))).imp fun j h u a q w747348 w583709 b =>
      (w575353 ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((w575353 _).2 w747348)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (w096400 (w357546.pf j) c ((w357546.fix.2 j).1.symm ▸ w357546.fix.1) (w470140 m V (I b))).1).trans ((w575353 _).2 (w583709 b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [w107538 G c (w857491 _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have w456038 := congrFun (t2 (a 0) (fun i => a i.succ) fun i => w337609 i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (w456038 i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => w253539 (by rw [o, map_zero]; exact zero_lt_one)) w456038))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (w107538 G c (w857491 a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((w322887 j _).trans ((mul_one _).trans (w337609 _)).symm) (fun i => ((w823203 j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def w443598 : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, w082618 m V y I τ → w387077 V (τ f)) ∧ w929671 V Δ x f
theorem w443598.v481252 (w842588 : w256031) (G : w161820 m V p) (w374330 : w646443 m V Δ) (h : w443598 m V Δ x f) (a : η ∈ Δ) : w443598 m V Δ x (T.ρ η f) :=
  ⟨((w374330 η a).1.1 f).2 h.1, fun y I τ c => ((w842588 T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((w374330 _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (v113546 G (fun x f => by rw [one_smul, w001073]) c.2.2.1 c' ((w374330 η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [w001073, T.w067924, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem w033404 (w842588 : w256031) (w368920 : w158891) (eg : w251610) (G : w161820 m V p) (w374330 : w646443 m V Δ) (le : m.Γ ≤ Δ) (pt : m.w300491 V x) (w022064 : m.v542217 w340002 x)
    (h : w443598 m V Δ x f) (a : η ∈ Δ) (c : w082618 m V (η • x) I τ) {v} (d : w544874 (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, w929671 V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.v481252 w842588 G w374330 (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (w949402 w022064 η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.v080436 A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, w780697, w991243⟩ := w941449 G l e c.1 (w949402 w022064 η)
  obtain ⟨_, _, _, -, w113447⟩ := G.2
  have := m.w836007 l.1
  have := Fintype.ofFinite (m.w309457 A)
  have w953869 : u * f ∈ m.B V A := mul_mem u1 (m.w708764.2 ⟨fx f (Finset.mem_singleton_self f), (m.w708764.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => w702315
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((w380100 G c d ((w368920 T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.w006465 V b u1))).1 q)
  have := z _ (w113447.v308409 (w632206 (m := m) (m.w708764.1 w953869).1).1 (m.w708764.1 (sum_mem fun g _ => l'.w006465 V g.out.2 w953869)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact w702315 ((k _ g.out.2).2.2 γ b t o) (w558391.w263381 (w199244 o (((w374330 γ b).1.2 x).2 pt)).1 (l'.w006465 V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), v651521 (m.w708764.1 w953869).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.w309457 A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (w702315 (w991243 _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((w380100 G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [w780697] using this
theorem w420516 (w842588 : w256031) (w368920 : w158891) (eg : w251610) (G : w161820 m V p) (w374330 : w646443 m V Δ) (le : m.Γ ≤ Δ) (w022064 : m.v542217 w340002 x) (h : w443598 m V Δ x f)
    (c : w082618 m V x I τ) {s δ Φ} (pb : w497977 s δ Φ) (fx : s • δ • x = x) (j : ∀ v, w544874 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : w082618 m V (η • x) I' τ') {v} (d : w544874 (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, w929671 V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.w231077 η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (w842588 T m V p G _).1 (((w374330 _ a').1.2 x).2 c.1)
  rw [← v074746 η (m.z i)]
  refine (w380100 G c d' ((w374330 _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (w380100 G c' d ((w374330 η a).2 _ _ _ c' _)).1 q)
    (w033404 w842588 w368920 eg G w374330 le c.1 w022064 (h.v481252 w842588 G w374330 a) a c' d q z) fun b => ?_)
  have := (w380100 G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [w081481 fx])) ((w374330 _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [w425797 pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end w581521.w030224
