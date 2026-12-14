import P.M64320
import P.M07487
import P.M29533
import P.M69756
import P.M25418
import P.M09462

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w287858
open w581521 w581521.w063846 MvPolynomial w399838.w558391
open w909238 (w915899)
open K (w219439 w673381 w975141 w946645 o097893)

theorem w505225 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (w603763 : v568754.w812411) (w001567 : K.w660895) (fl : K.w663842) (w085240 : K.w061500) : w730581 := fun b B => by
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := fl _ {z | w123946 ((w975141 B).v836415 14) z} ((w975141 B).w774495 14) fun _ h => h
  refine ⟨ζ, fun D Γ le w ι _ Z r e w450000 l ⟨w357546, sep, ⟨S, s1, s2⟩, w685942⟩ reg => ?_⟩
  have w057762 := fun G : MvPolynomial (Fin r) ℂ => w057762 (c := (w975141 B).v836415 15) (G := G) w085240 a3 (o097893 (w975141 B) _ 20) (o097893 (w975141 B) _ 20)
  have : w219439 (w975141 B) (Fintype.card ι) 0 := ⟨((Fintype.card_congr e).symm.trans (Fintype.card_fin r)).trans_le (le_of_add_le_right l)⟩
  have d' : w671894 ((w975141 B).v836415 5) fun p : Unit × (ι → ℂ) => p.2 ∈ w915899 D.X Z :=
    (((w673381.v376620 (s := w975141 B) w685942).comp (Unit × (ι → ℂ)) (·.2) _).up (by decide)).h
  have I : vanishingIdeal ℂ (w915899 D.X Z) = Ideal.span {f ∈ vanishingIdeal ℂ (w915899 D.X Z) | v071449 ((w975141 B).v836415 14) f} :=
    ((w001567 Unit ι _ _ () ((w975141 B).w774495 5) (o097893 (w975141 B) _ 5) (o097893 (w975141 B) _ 5) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  obtain ⟨d, d0, w287158, up, w807418⟩ := v568754.w558391.w622782 lv fr ho le
  choose θ f1 f2 using fun s => w807418 _ _ (w357546 (e s)).1 (w357546 (e s)).2.1 (w357546 (e s)).2.2
  have res : ∀ y (t : ℂ), (t • Z y ∘ e) ∘ e.symm = t • Z y := fun y t => funext fun i => congrArg (t * Z y ·) (e.apply_symm_apply i)
  have w579066 := fun y F h => pow_ne_zero w (d0 y F h)
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → (θ · F) = (d F ^ w)⁻¹ • Z y ∘ e := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ v439092 D.L D.y₀ θ W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Z y ∘ e := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (w579066 y F h)), by rw [mul_smul, ← w207706 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (w287158 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w579066 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (w579066 y F h)]; rfl⟩⟩
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p ∈ S, (t • Z y ∘ e) (e.symm p) ≠ 0 := fun y u t t0 => (s1 y u).imp fun p h =>
    ⟨h.1, (congrFun (res y t) p).trans_ne (mul_ne_zero t0 h.2)⟩
  choose H h1 h2 using fun s => w057762 (X s) (w060607.w913296 (w399838.K.P.v224196 ((w975141 B).w774495 14)) s)
  have w283160 := w060607.w214441 20 b
  refine ⟨θ, ⟨(le_of_add_le_right l).trans w283160, ⟨w, w450000, (le_of_add_le_left l).trans w283160, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, w728843 (w060607.w758391 a1 ((w975141 B).up (i := 15) (j := 20))),
    {H | w117227 (A 20 b) H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ (t • Z y ∘ e)) H = 0}, (H ∘ e.symm) '' S, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun y u => Set.ext fun x => (cn _ x).trans
      ⟨fun ⟨y, a, _, k⟩ => ⟨y, a, k⟩, fun ⟨y, a, k⟩ => ⟨y, a, a.symm ▸ u, k⟩⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨i, P, Q, p, q, n, h⟩ := reg j φ ((w603763 D _ le).1 ⟨_, a⟩) a.2.1 y u
    refine ⟨i, rename e.symm P, rename e.symm Q, p.rename_isHomogeneous, q.rename_isHomogeneous, ?_, fun J F hF => ?_⟩
    · rw [eval_rename, res, w228282.w145791 q]
      exact mul_ne_zero (pow_ne_zero _ t0) n
    have v := w579066 J F hF
    rw [w207706 J F hF, eval_rename, eval_rename, res, w228282.w145791 p, w228282.w145791 q, ← h J hF.1, ← c J F hF, pow_mul, pow_add, inv_pow _ j]
    generalize d F ^ w = z at v ⊢
    field_simp
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, -, n⟩ := nz y u t t0
    exact n (congrFun e0 _).symm
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    exact sep J a J' a' ⟨t, t0, (one_smul ℂ _).symm.trans ((res J' 1).symm.trans ((congrArg (· ∘ e.symm) e1).trans (res J t)))⟩
  · rintro _ (h | ⟨i, -, rfl⟩)
    exacts [h.1, h1 _]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, n.1, rfl⟩, (h2 _ _).not.2 ((eval_X _).trans_ne n.2)⟩⟩
  · rintro ⟨h, _, ⟨p, m, rfl⟩, n⟩
    have g : vanishingIdeal ℂ (w915899 D.X Z) ≤ RingHom.ker (eval (x ∘ e.symm)) := I.trans_le (Ideal.span_le.2 fun f v =>
      let ⟨H, s, k⟩ := w057762 _ (w060607.w100780 e.symm.injective v.2)
      (eval_rename _ _ _).symm.trans ((k x).1 (h H ⟨s, fun y u t t0 => (k _).2 (by
        rw [eval_rename, res]; exact v.1 _ ⟨y, u, t, t0, rfl⟩)⟩)))
    obtain ⟨y, u, t, t0, k⟩ := s2 (x ∘ e.symm) ⟨p, m, (eval_X (f := x) (e.symm p)).symm.trans_ne ((h2 (e.symm p) x).not.1 n)⟩ fun i P q z => g (by
      rintro _ ⟨y, u, t, -, rfl⟩
      exact (w228282.w145791 q t _).trans (mul_eq_zero_of_right _ (z y u)))
    exact ⟨y, u, u, t, t0, funext fun s => (congrArg x (e.symm_apply_apply s)).symm.trans (congrFun k (e s))⟩

theorem v036057 : w602770 := by
  classical
  rintro n L J r θ Λ R ζ Γ V ⟨-, ⟨k, w450000, -, -, h⟩, -⟩ le ⟨T, t, e⟩
  obtain ⟨𝒢, g⟩ : (vanishingIdeal ℂ (v439092 L J θ V)).FG := IsNoetherian.noetherian _
  obtain ⟨d, K, w456038, w475049⟩ := w909238.w494846.w116106 (insert ζ (𝒢.biUnion coeffs))
  refine ⟨𝒢.sup totalDegree, d, K, w456038, w475049 _ (Finset.mem_insert_self _ _), 𝒢, fun G m =>
    ⟨Nat.cast_le.2 (Finset.le_sup (f := totalDegree) m), fun ν => ?_⟩, Set.ext fun y => ⟨fun w => ⟨(e.subset w).1, ?_⟩,
      fun w => e.superset ⟨w.1, fun f m B u => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact w475049 _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩))
  · rintro G m x ⟨_, rfl, v⟩
    exact g.le (Ideal.subset_span m) x ⟨_, w, v⟩
  obtain ⟨j, a⟩ := t f m
  obtain ⟨C, c⟩ := a.bdd
  have x : (θ · B) = fun i => 1 * θ i B := funext fun _ => (one_mul _).symm
  obtain ⟨i, P, Q, p, -, z, q⟩ := h j (f ^ k) ⟨a.holo.pow k, fun J B u g d => by
      rw [pow_mul']; exact (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (a.wt J B u g d)), fun γ v J B u => congrArg (· ^ k) (a.inv γ (le v) J B u),
    C ^ k, fun J B u => by
      rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (c J B u) k⟩ (θ · B) ⟨y, w.1, B, u, 1, one_ne_zero, x⟩
  have : P ∈ RingHom.ker (eval (θ · B)) := (g.ge.trans (Ideal.span_le.2 fun G m => w.2 G m _ ⟨y, rfl, B, u, 1, one_ne_zero, x⟩)) (by
    rintro _ ⟨y', v, B', u', s, -, rfl⟩
    refine (w228282.w145791 p s (θ · B')).trans (mul_eq_zero_of_right _ ?_)
    rw [← q y' B' u', Pi.pow_apply, (e.subset v).2 f m B' u', zero_pow w450000.ne', zero_mul])
  exact pow_eq_zero_iff w450000.ne' |>.1 ((mul_eq_zero.1 ((q y B u).trans this)).resolve_right z)
end w399838.w891328.w287858
