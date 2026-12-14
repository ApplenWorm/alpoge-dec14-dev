import P.M14044
import P.M92544
import P.M76477
import P.M84981

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w632733.w816339
open Matrix MvPolynomial Module w581521.L w581521.w234091 w581521.w964983.P w581521.w926680.w682902
open w581521.w624951.P (w556295)
open w810138 (w478944)
open w810138.F (w340002 v089376)
open W (w039537 v099498 v200799 w381933 w275580)
variable {D D' : w063846} {C : D.v410370} {C' : D'.v410370} {M M' r r' q L : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {z' : w295602 D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, w478944 (z y) (z y') → ∃ γ ∈ D.w499190 M, y' = v089970 γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w340002, σ a = a) → ∀ y y', v089376 D.X (C.θ M) σ y y' → w478944 (fun i => σ (z y i)) (z y')
theorem w555009 (s : ∀ a ∈ w340002, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (w556295.2 (C.base M p d).2)
theorem w731930 {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : w478944 (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (w406886.w145791 h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem w557443 (w059037 : w363655) (w130284 : v783488.w832119) {w Δ : ℕ} (E : v200799 D M w z Δ) (Z : w381933 D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨⟨β, hβ⟩, -⟩ := w059037 D
  have w488112 : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, w513829⟩ := E.w729444 β hβ y hy
    w513829 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, w488112, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, w450000, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ w186267 (E.w357546 i) (w638585 (E.w357546 j) k))
  have w733864 : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.w387038 M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (w556295.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (w488112 y' h.2.1)
  refine w416847 (fun o => w488112 y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (w488112 y' h.2.1) fun i l => ?_
  have key := congrArg σ (w979629 c (w186267 (E.w357546 i) (w733864 ((r1 l j).map σ.symm.toRingHom))).1.1
    (w186267 (E.w357546 l) (w733864 ((r1 i j).map σ.symm.toRingHom))).1.1 (w733864 (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := w731930 h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (w555009 s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := w731930 h'
  obtain ⟨v, w573381⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun w573381 i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun w573381 a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : w365847) (b : w962288 D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (w763331 : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' w763331 d d'
theorem both (s : ∀ a ∈ w340002, σ a = a) {y y' u} (m : C.w180751 σ y y' u) (g : w217210 L (u L) 1) :
    w478944 (fun i => σ (z y i)) (z y') ∧ w478944 (fun i => σ (z' (w039537 α y) i)) (z' (w039537 α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (w555009 s E.pos.1 E.pos.2)).2 _ _ _ m
    (w917721 ((C.wf _ _ _ _ m).2.2.2.1 M L w763331 d) (w825642 d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 w763331 d' (w555009 s E'.pos.1 E'.pos.2) m g)⟩
theorem w767269 (a2 : w810138.F.w410957) (c2 : F.w171972) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (v099498 (z y)) ℂ, FiniteDimensional (v099498 (z y)) K ∧
    IsGalois (v099498 (z y)) K ∧ finrank (v099498 (z y)) K ∣ Nat.card (w427199 D.n (ZMod L))ˣ ∧ v099498 (z' (w039537 α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨w763331.ne'⟩
  have := (v728609 D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[v099498 (z y)] ℂ, ∀ a ∈ w340002, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : w340002 ≤ v099498 (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[v099498 (z y)] ℂ, ∃ v, C.w180751 σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ w763331 d3 (w555009 (s σ) w763331 d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' w763331 d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ v099498 (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (w416847 (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((v674970 D (w964141 C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (w912113 E.pos.2 g1))).1
    rw [w303234] at this
    exact ⟨_, this⟩
  choose v w573381 using ex
  have un : ∀ {σ u u'}, C.w180751 σ y y u → C.w180751 σ y y u' → w217210 L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, w747348, w583709, w462446⟩ := (w964141 C).v481252 m (one_mem _) (by rw [w964983.P.v834731]; exact m')
    obtain rfl := w240050.w707307.v456095 c2 w747348 hy w583709.symm
    simpa only [Units.val_one, mul_one, one_mul] using w462446 L w763331
  let f : (ℂ ≃ₐ[v099498 (z y)] ℂ) →* w427199 D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (w964141 C).one' hy (one_mem _)
    rw [w964983.P.v834731] at m
    exact (w172346.1 (un m (w573381 1))).trans (map_one _)⟩, fun σ τ => (w172346.1 (un (C.mul _ _ _ _ _ _ _ (w573381 τ) (w573381 σ)) (w573381 (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, w456038, w475049, w303567, w824431⟩ := w704094 a2 (w320920 (z y)) f.toHomUnits
  refine ⟨K, w456038, w475049, w303567, sup_le (fun a h => w824431 a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    w824431 _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' w763331 d d' (s σ) (w573381 σ) (w172346.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' w763331 d d' in
theorem v343061 (a2 : w810138.F.w410957) (dq : w810138.w527224.w721935) (c2 : F.w171972) (w130284 : v783488.w832119) : w198690 := fun w059037 _ _ fn _ S D D' r r' M M' w w' z z' Δ N w314287 E E' Z Z' => by
  replace E := w557443 w059037 w130284 E Z
  replace E' := w557443 w059037 w130284 E' Z'
  have w450000 : ∀ D : w063846, 0 < (w825663 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (w084195 (R := ℚ) D.mem)))
  have w763331 := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos w314287 2) (w450000 D)) (w450000 D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (w825663 D.L ℤ).det.natAbs * (w825663 D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (w825663 D'.L ℤ).det.natAbs * M ∣ L := ⟨(w825663 D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (w825663 D'.L ℤ).det.natAbs * M' ∣ L := ⟨(w825663 D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have w485701 := (dvd_mul_left _ _).trans d2
  have w531433 := E.pos.2.trans d3
  rw [← hL] at w763331 ⊢
  have : NeZero L := ⟨w763331.ne'⟩
  have := (v728609 D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (v728609 D.n).2, fun α I w807418 => ?_⟩
  obtain ⟨α', b⟩ := w249320 I w807418
  have w391106 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w340002, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (w039537 α y') i * z' y' j = t * σ (z (w039537 α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ w763331 w531433 (w555009 s w763331 w531433)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E w763331 w485701 d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ w340002 w657967.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ w340002 w657967.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := w391106 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (w427199 n (ZMod L))ˣ) I.2.1.symm]
    exact w767269 fn b E' E w763331 w485701 d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := w391106 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := w767269 fn b.symm E E' w763331 d3 d2 a2 c2 (y := w039537 α y) (b.hom.1.2 y hy)
    rw [← w528135, b.inv.2, w288143] at this
    exact this

end w581521.w632733.w816339
