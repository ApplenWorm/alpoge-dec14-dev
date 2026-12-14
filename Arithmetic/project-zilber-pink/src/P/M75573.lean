import P.M80438
import P.M42865
import P.M81562

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.M.w245814
open MvPolynomial Matrix K K.P w060607 w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w934757
open scoped w581521.w397618.w858269
variable {T : w534253} {m : T.w558391} {ξ : T.X} {F : ℕ → ℕ}
theorem w242902 (x : T.X) (P : MvPolynomial m.κ w340002) : aeval (w594299 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ _).symm
theorem spec (h : v893965 ξ) (w) (u : w ∈ Set.range (w594299 m)) (P : MvPolynomial m.κ w340002) (z : aeval (w594299 m ξ) P = 0) : aeval w P = 0 := by
  obtain ⟨x, rfl⟩ := u
  rw [w242902, (map_eq_zero_iff _ h).1 ((w242902 ξ P).symm.trans z), map_zero]
theorem w805087 (m : T.w558391) : (aeval (R := w340002) m.z).toRingHom.IsIntegral := fun a => by
  obtain ⟨P, p, q, r⟩ := m.v294300 a
  obtain ⟨Q, rfl, -, k⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := w340002) m.z).toRingHom) P).2 fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
  exact ⟨Q, k, (Polynomial.eval_map _ _).symm.trans q⟩
variable (g : w265480 F)
include g
theorem val (id : w660895) : w026662 (w733626 F) := fun T m R h ξ x f d gen fx n r => by
  let s := w601798 g h.1
  have : w219439 s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have lc := v807956 (s := s) (τ := Unit) (c := fun _ => T.ev ξ f / T.ev ξ d) g id (o097893 s _ _) (o097893 s _ _) (w377051 h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen)
    fun _ => (r ()).imp fun _ q => ⟨w172116 q.1 (s.up (i := 0)), q.2⟩
  have n' : T.ev ξ d ≠ 0 := fun z => n (by rw [(map_eq_zero_iff _ gen).1 z, map_zero])
  have := fun Q : {Q // v071449 (s.v836415 12) Q ∧ eval (Sum.elim (w594299 m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0} => (v921748.v376620 (s := s) (w665444 Q.2.1)).comp
  refine w644784 (s := s) g (fun w => ∀ Q : {Q // v071449 (s.v836415 12) Q ∧ eval (Sum.elim (w594299 m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0},
    eval (Sum.elim w.1 fun _ => w.2) Q.1 = 0) 99 (fun ⟨_, a, z⟩ => ?_) (Set.Finite.countable ?_)
  · obtain ⟨Q, rfl⟩ := lift a
    obtain ⟨u, N, e⟩ := w348245 (L := ℂ) m.z f d Q
    refine (eval_map _ _ _).trans ((e _ n).trans ?_)
    rw [(map_eq_zero_iff _ gen).1 ((div_eq_zero_iff.1 ((e _ n').symm.trans ((eval_map _ _ _).symm.trans z))).resolve_right
      (pow_ne_zero _ n')), map_zero, zero_div]
  obtain ⟨p, p1, p2⟩ := w805087 m f
  obtain ⟨H, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 fx)
  have e : ∀ (x : T.X) (y : ℂ), aeval (Sum.elim (w594299 m x) fun _ : Unit => y) (p.eval₂ (rename .inl).toRingHom (rename .inl H * X (.inr ()))) =
      p.eval₂ ((T.ev x).toRingHom.comp (aeval m.z).toRingHom) (T.ev x (aeval m.z H) * y) := fun x y =>
    (Polynomial.hom_eval₂ _ _ (aeval (R := w340002) (Sum.elim (w594299 m x) fun _ : Unit => y)).toRingHom _).trans (congrArg₂ (p.eval₂ · ·)
      (RingHom.ext fun P => (aeval_rename _ _ _).trans (w242902 x P))
      ((map_mul _ _ _).trans (congrArg₂ _ ((aeval_rename _ _ _).trans (w242902 x H)) (aeval_X _ _))))
  have z := lc _ ((e ξ _).trans ((congrArg (p.eval₂ _) (mul_div_cancel₀ (T.ev ξ f) n')).trans
    ((Polynomial.hom_eval₂ _ _ (T.ev ξ).toRingHom f).symm.trans (by rw [p2, map_zero]))))
  exact ((Polynomial.finite_setOf_isRoot (p1.map _).ne_zero).preimage (mul_right_injective₀ n).injOn).subset fun y u =>
    (Polynomial.eval_map _ _).trans ((e x y).symm.trans ((eval_map _ _ _).symm.trans ((Ideal.span_le (I := RingHom.ker
      (eval (Sum.elim (w594299 m x) fun _ => y)))).2 (fun Q v => u ⟨Q, v⟩) z)))
omit g in
theorem w175070 {x I τ} (n : T.ev x (m.z (I 0) * m.J I) ≠ 0) (t : w268332 m x I τ) (f : T.R) :
    IsAlgebraic (Algebra.adjoin w340002 (Set.range (m.z ∘ I))) f := by
  obtain ⟨-, -, -, -, k⟩ := w858269.w667821 m I fun z => n (by rw [z, map_zero])
  refine w320139 T.ι w644635 (algebraicIndependent_iff.2 fun P z => map_injective _ (algebraMap w340002 ℂ).injective
    (MvPolynomial.funext fun w => ?_)) fun D d z => ?_
  · have : ((coeToMvPowerSeries.algHom ℂ).restrictScalars w340002).comp (aeval fun b => C (w594299 m x (I b)) + X b) = τ.comp (aeval (m.z ∘ I)) :=
      MvPolynomial.algHom_ext fun b => by simp [t.2, w594299]
    have := congrArg ((aeval fun b => w b - w594299 m x (I b)).restrictScalars w340002) 
      (show aeval (fun b => C (w594299 m x (I b)) + X b) P = 0 by simpa [z] using AlgHom.congr_fun this P)
    rw [comp_aeval_apply] at this
    simpa [aeval_def] using this
  · have d' : w132905 T.ι (D ∘ T.ι) := ⟨fun a b => (congrArg D (map_add _ a b)).trans (d.1 _ _), fun a b => (congrArg D (map_mul _ a b)).trans (d.2 _ _)⟩
    obtain ⟨ψ, e⟩ := d'.hom
    exact d'.v784864 (A := m.A ⊤ ⊤) w644635 (fun a => (e _).2.symm.trans (congrArg TrivSqZeroExt.snd (m.w349825
      (S := ψ.eqLocus ((TrivSqZeroExt.inlHom _ _).comp T.ι)) (fun c _ => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (w858269.w707316 d c)))
      (fun i => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (k D d z i))) a.2))) (m.w159352 f).isAlgebraic
theorem w786356 (w853816 : w273120 F) (w536605 : w530540 F) (w279251 : w447751 F) : w785269 (w733626 F) := fun T m R h x I τ f b xs n t sf => by
  classical
  let s := w601798 g h.1
  have : w219439 s (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have : w219439 s T.n 0 := ⟨h.2.2.2.1⟩
  have := w296653 (s := s) g
  obtain ⟨ξ, gen⟩ := (w853816 T m R h).2.1
  have := (w673381.v376620 (s := s) (R := s.v836415 1) (w279251 T m R h Unit (fun _ => f) (o097893 s _ 0) fun _ => sf)).comp
  obtain ⟨P, p1, p2, y, w042049⟩ := w644784 (s := s) g (fun w : (Fin (T.n + 1) → ℂ) × ℂ => ∃ v : m.κ → ℂ,
    (v, fun _ : Unit => w.2) ∈ Set.range (fun x => (w594299 m x, fun _ : Unit => T.ev x f)) ∧ v ∘ I = w.1) 20 ⟨_, ⟨ξ, rfl⟩, rfl⟩
    ((v892529 (w175070 n t f) gen).countable.mono (by
      rintro y ⟨v, ⟨x, e⟩, u⟩
      obtain rfl : w594299 m x = v := congrArg Prod.fst e
      exact ⟨T.ev x, fun a v => AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact congrFun u i) v, congrFun (congrArg Prod.snd e) ()⟩)) (by decide) ()
  refine w324956 (s := s) g (o097893 s _ _) (y := w594299 m x ∘ I) (fun i => w758391 (xs (I i.1, ())) (s.up (i := 0))) (t.1 f ▸ w948650 (s := s) (j := 1) g
    (fun i => w758391 (xs i) (s.up (i := 0))) (((w536605 T m R h f).2 sf).1 x)) p1 w042049 ?_ (b, ())
  obtain ⟨P, rfl⟩ := lift p1
  have : aeval (Sum.elim (fun i => m.z (I i.1)) fun _ => f) P = 0 := (map_eq_zero_iff _ gen).1 ((comp_aeval_apply _ _ _).trans
    ((congrArg (aeval · P) (funext (by rintro (_ | _) <;> rfl))).trans ((eval_map _ _ _).symm.trans p2)))
  rw [aeval_map_algebraMap, ← map_zero τ, ← this, comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Sum.rec (fun i => (t.2 _).symm) fun _ => rfl))
theorem w107538 (id : w660895) (w022064 : w758404 F) : w951829 (w733626 F) := fun T m R h ξ e t t' gen he r => by
  classical
  let s := w601798 g h.1
  by_cases d0 : (of fun a b => T.d a (t b)).det = 0
  · unfold w534253.w907786
    rw [d0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, div_zero, map_zero]
    exact fun _ => ⟨X (.inr ()), w913296 (v224196 (s.w774495 99)) _, eval_X _, 1, (eval_X _).trans_ne one_ne_zero⟩
  have : w219439 s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have : w219439 s T.n 0 := ⟨h.2.2.2.1⟩
  have : w219439 s T.k 0 := ⟨h.2.2.2.2.1⟩
  have := w296653 (s := s) g
  let E : T.Ω →ₐ[w340002] ℂ := ⟨e, fun c => (he _).trans ((T.ev ξ).commutes c)⟩
  let c : m.κ ⊕ Fin T.n ⊕ Fin T.n → T.Ω := Sum.elim (T.ι ∘ m.z) (T.φ ∘ Sum.elim t t')
  have r' : ∀ j, w816339 ℂ (s.v836415 j) (w594299 m ξ) fun l => e (c (.inr l)) := fun j => by
    rintro ⟨b | b, -⟩
    exacts [(r (b, .inl ())).imp fun _ q => ⟨w172116 q.1 (s.up (i := 0)), q.2⟩, (r (b, .inr ())).imp fun _ q => ⟨w172116 q.1 (s.up (i := 0)), q.2⟩]
  have w382967 : ∀ P : MvPolynomial _ w340002, eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) (map (algebraMap w340002 ℂ) P) = E (aeval c P) := fun P =>
    (eval_map _ _ _).trans ((congrArg (aeval · P) (funext (Sum.rec (fun i => (he _).symm) fun _ => rfl))).trans
      (comp_aeval_apply _ E P).symm)
  have lc := v807956 (s := s) g id (o097893 s _ _) (o097893 s _ _) (w377051 h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen) (r' 1)
  generalize hN : (of fun a b => T.d a (t b)) = N at d0
  have ex : ∀ a, ∃ D, w132905 (RingHom.id _) D ∧ ∀ y, D (T.φ y) = T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y) := fun a => by
    obtain ⟨ψ, p⟩ := w132905.hom (i := T.φ) (δ := fun y => T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y))
      ⟨fun u v => by simp [dotProduct, mul_add, Finset.sum_add_distrib], fun u v => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]⟩
    exact (w974392 T.φ.injective ψ fun y => (p y).1).imp fun D q => ⟨q.1, fun y => (q.2 y).trans (p y).2⟩
  choose D d1 d2 using ex
  have := fun (Q : {Q // v071449 (s.v836415 12) Q ∧ eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) Q = 0}) l =>
    (v921748.v376620 (s := s) (w665444 (w501259 Q.2.1 l))).comp
  have w482155 : ∀ a (Q : {Q // v071449 (s.v836415 12) Q ∧ eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) Q = 0}),
      ∑ l, e (D a (c l)) * eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) (pderiv l Q.1) = 0 := fun a ⟨_, u, z⟩ => by
    obtain ⟨Q, rfl⟩ := lift u
    have := congrArg e (v113546 (d1 a) (w858269.w707316 (d1 a)) c Q)
    rw [(map_eq_zero E).1 ((w382967 Q).symm.trans z), (d1 a).v665726, map_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun l _ => by rw [pderiv_map, w382967, map_mul]; rfl).trans this.symm
  have t1 : ∀ a b, e (D a (c (.inr (.inl b)))) = (1 : Matrix _ _ ℂ) a b := fun a b => by
    have := congrFun₂ (nonsing_inv_mul N (Ne.isUnit d0)) a b
    rw [show c (.inr (.inl b)) = T.φ (t b) from rfl, d2, show (N⁻¹ a ⬝ᵥ fun l => T.d l (t b)) = (N⁻¹ * N) a b by rw [← hN]; rfl, this]
    simp [one_apply, apply_ite]
  refine w022064 _ _ (s.v836415 98) (s.w774495 _) (o097893 s _ _) (o097893 s _ _) _ _ _ (r' 98) (w644784 (s := s) g
    (fun w : ((m.κ → ℂ) × (Fin T.n ⊕ Fin T.n → ℂ)) × ℂ => ∃ V : Fin T.n → m.κ ⊕ Fin T.n ⊕ Fin T.n → ℂ,
      (∀ a (Q : {Q // v071449 (s.v836415 12) Q ∧ eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) Q = 0}),
        ∑ l, V a l * eval (Sum.elim w.1.1 w.1.2) (pderiv l Q.1) = 0) ∧ (∀ a b, V a (.inr (.inl b)) = (1 : Matrix _ _ ℂ) a b) ∧
      w.2 = (of fun a b => V a (.inr (.inr b))).det ^ T.k) 98 ⟨fun a l => e (D a (c l)), w482155, t1, ?_⟩
    ((Set.countable_singleton ((of fun a b => e (D a (c (.inr (.inr b))))).det ^ T.k)).mono ?_))
  · rw [w534253.w907786, w534253.w907786, hN, mul_div_mul_left _ _ ((map_ne_zero_iff _ w644635).2 T.w450665.1), ← map_div₀, mul_div_mul_left _ _ T.h.ne_zero,
      ← div_pow, div_eq_inv_mul, ← Ring.inverse_eq_inv, ← det_nonsing_inv, ← det_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det]
    exact congrArg (·.det ^ _) (Matrix.ext fun a b => congrArg e (d2 a (t' b)).symm)
  · rintro _ ⟨V, v1, v2, rfl⟩
    refine congrArg (·.det ^ _) (Matrix.ext fun a b => sub_eq_zero.1 (w277042 E c (fun l => V a l - e (D a (c l))) (fun P z => ?_) (.inr (.inr b))
      fun D' d k => w858269.v407508 (hN ▸ d0 :) d (fun b => k (.inr (.inl b)) (sub_eq_zero.2 ((v2 a b).trans (t1 a b).symm))) _))
    simp only [← w382967, ← pderiv_map]
    have := lc P ((eval_map _ _ _).symm.trans ((w382967 P).trans (by rw [z, map_zero])))
    generalize map (algebraMap w340002 ℂ) P = Q at this
    refine And.right (a := eval (Sum.elim (w594299 m ξ) fun l => e (c (.inr l))) Q = 0) ?_
    induction this using Submodule.span_induction with
    | mem Q u => exact ⟨u.2, by simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((v1 a ⟨Q, u⟩).trans (w482155 a ⟨Q, u⟩).symm)⟩
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, mul_add, Finset.sum_add_distrib, p.1, p.2, q.1, q.2, add_zero, and_self]
    | smul u _ _ p => simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, p.1, mul_zero, zero_add, mul_left_comm _ (eval _ u),
        ← Finset.mul_sum, p.2, and_self]
theorem w444864 : w026662 (w733626 F) := val g v783589.w001567
theorem w186455 (w022064 : w758404 F) : w951829 (w733626 F) := w107538 g v783589.w001567 w022064

end w399838.M.w245814
