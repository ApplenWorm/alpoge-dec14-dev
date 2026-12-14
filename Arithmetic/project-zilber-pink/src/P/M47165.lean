import P.M64425
import P.M68619

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Finset w063846 w581521.L Complex Polynomial
open w933418 (Frame w289150 Over w940399 v159054 v083616)
open w380013 (w579524 w394300 w387038)

variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {d d' : ℕ} {x : w295602 D.n ℝ} {δ α β : w427199 D.n ℚ} {γ : w473129 D.n}
theorem w728465 (α β : w427199 D.n ℚ) : v083616 (α * β) = v083616 α * v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w354353 (α β : w427199 D.n ℚ) : v159054 (D' := D) (α * β) x = v159054 (D' := D) α (v159054 (D' := D) β x) :=
  (congrArg (· *ᵥ x) (w932100 α β)).trans (mulVec_mulVec x _ _).symm
theorem w149260 : v159054 (D' := D) (w430843 γ) x = v089970 γ x := congrFun (v286093.w555126 γ) x
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨w954675.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (w354353 α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : w427199 D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem w316940 (lv : F.w249175) (h : γ ∈ D.w499190 3) : w940399 D D 1 (w430843 γ) :=
  have k : ∀ γ ∈ D.w499190 3, D.Hom D (w430843 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, w430843 γ⁻¹, k _ (inv_mem h), (w619373 γ).2, (w619373 γ).1, fun i j => by simp [w430843]⟩
theorem w291651 (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : w779882 e.v (v083616 α) := fun i j => by
  have := Top.w959494.w033074 e.v.w173738 (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.w959494.v791575 e.v.w173738 e.v.hp.1 (v176317 _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem w672214 (A : w427199 D.n ℤ) : w779882 e.v (v083616 (w933418.w277309 A)) := w291651 p.coprime_one_left fun i j => by simp
theorem w574410 {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : w427199 N ℂ} (h : w560912 w k) (f : ℂ[X]) : w560912 w (aeval k f) ∧ w683382 q (aeval k f) = aeval (w683382 q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), w051372 (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, w687994 q ih.1 h⟩

variable (H : w947202 e) {c : w289150 e.w C e.s 3} (w871141 : c ∈ e.𝒜 3) {E : w387038 e}
include H w871141
theorem w277735 (w109143 : w851079) (R : w799124 e x δ) {ξ : c.R →+* e.w.V} (o : c.w662836 ξ x E) :
    ∃ w005195 G, e.ι.comp w005195 = ξ ∧ w394300 e c e.w836620 w005195 G ∧ w560912 e.s.w (G.map (w040329 e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, w845128, z, η, η', K, k, s, s', r, r', g, eq⟩ := v224196 H w871141 w871141 cd hk o ((congrArg (c.w662836 ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have w779923 := w454723 F (w082872 o) (e.hH.2.1 ▸ e.hH.1.w825663)
  have sp := (w109143 D x (w082872 o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have w085608 : aeval (v083616 δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have w093127 : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ w022064 δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, w171982⟩ : ∃ P : ℂ[X], (∀ b ∈ w022064 δ, P.eval b = wt b) ∧ P.map (v458770 e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : v458770 e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.w959494.w175868 e.v.w173738 ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • v337716 x) = aeval (v083616 δ) P := w056256 sp.map w085608 fun b z h t => by rw [hw z b h, w344270 h, ev b (w093127 b t)]
  have hP : v674267 e.s E x = aeval k P := v745273 F ((F.2.1 _).symm.trans (a0 ▸ w982358 eq P))
  have w450000 : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    v745273 F ((w982358 eq _).symm.trans (by rw [w085608, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := w227771 e H.w895915 H.w644784 a z (fun j => η' (c.t j) - η (c.t j)) (w167416 (z := ξ)
    (B := (w683382 e.s.low k - 1) * w683382 e.s.low K) (by
      rw [sub_mul, one_mul, ← w687994 _ g.1 r.w113447.1, transpose_sub, mul_sub, ← r.w707046, ← r'.w707046, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (w040329 e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (w462018 fun b y w253539 h => not_lt.1 fun l => ?_)
        (w462018 fun b y w253539 h => (r.w113447.w648953 _ b y w253539 h).ge)
      replace h : w683382 e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := w093127 _ ((smul_eq_zero.1 ((w344270 h _).symm.trans (by
        rw [← (w574410 _ g.1 _).2, w450000]; exact zero_mulVec y))).resolve_right w253539)
      have u : w683382 e.s.low (v674267 e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [w779923.w683382]; simp
      have x0 : v337716 x ≠ 0 := fun t => w253539 (by
        rw [v674267, t, smul_zero, mulVec_zero, w611040, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have w249014 : v083616 δ *ᵥ v337716 x = (1 : ℂ) • v337716 x := by
        rw [one_smul]; exact (w801708 (w343542 δ) x).symm.trans (congrArg v337716 fx)
      rw [hP, (w574410 _ g.1 _).2, w344270 h, ev _ m, (hr _ m).2 1 (w093127 _ ((smul_eq_zero.1 ((w344270 w249014 _).symm.trans (by
        rw [w085608, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 w249014).symm.trans (by
          rw [w758509, smul_mulVec, w567354, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact w253539 u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := w124499 H w845128 ζ
  obtain ⟨G, u⟩ := w124499 H w871141 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.w113447.v308409
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, w142278 w779923 (h' := (v674267 e.s E x).map (v458770 e)) (fun i j l => (congrArg (v458770 e) (w779923 i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, w982358 v, ← congrArg (aeval (k.map (v458770 e))) w171982]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (v458770 e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem w435575 {ξ : c.R →+* e.W} {G : w427199 e.s.N e.W} (o : c.w662836 (e.ι.comp ξ) x E) (u : w394300 e c e.w836620 ξ G)
    (fl : w560912 e.s.w (G.map (w040329 e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ w005195 φ E', b.w662836 (e.ι.comp w005195) x E' ∧ w933418.Lift b φ ∧ w933418.w925180 (e.Φ b φ) ∧
      e.w836620.comp w005195 = RingHom.comp w005195 φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, w040329 e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨w884060, -⟩, -⟩, rfl⟩ := H.wn 3 c w871141 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : w560912 e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := w884060.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have w590009 : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c w871141 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((w925577 e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (w040329 e e.ι) p)).trans_lt (v176317 _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, w841755, η, k, y, φ', w628036, ⟨E', o'⟩, s, f', w596585⟩ := e.w369873.can 3 c w871141 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((w687994 q (fg.v308409 i) fg).symm.trans ((congrArg (w683382 q) i).trans (w051372 q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [w590009, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, w380013.w237790, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := v754230 H w841755 w871141 dvd_rfl dvd_rfl p.coprime_one_left (w150567 one_pos) w628036 o' (by rw [s, w221738]; exact o)
  obtain ⟨ζ, rfl⟩ := w227771 e H.w895915 H.w644784 b y _ (w167416 r.w707046 (w462018 fun b y w253539 h => (r.w113447.w648953 _ b y w253539 h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b w841755 φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.w113447.v308409
  obtain ⟨-, -, h, hΦ⟩ := (e.w369873.phi 3 b w841755).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (w040329 e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (w040329 e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (v458770 e))).mul (fl.mul r.w113447.1)).mul ((w560912.map w596585 (map_zero _)).v308409 j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change w560912 e.s.w (Y'.map (w040329 e e.ι) * ((e.Φ b φ').map (w040329 e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, w841755, ζ, φ', E', o', f', w596585, (H.ty 3 b w841755 φ' f' _ _ Y' t').2 ((w146442 e).2 fun i k l => inj _ (this i k l))⟩

omit H w871141
theorem w007366 (w895915 : w380013.w557007) (w644784 : w380013.w460388) (lv : F.w249175) (c2 : F.w171972) (m0 : w234091.v132643) (w109143 : w851079) (ok : w380013.w183076) (ty : w380013.w090124)
    (nat : w380013.w670887) (fb : w380013.w920562) (w656176 : w380013.w366161) : w790826 := fun D C g S => (v706521 w895915 w644784 c2 ok ty nat fb w656176 D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, w871141, ξ, E, o⟩ := e.w369873.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := w277735 H w871141 w109143 R o
  obtain ⟨b, w841755, ζ, φ, E', o', f, w596585, cm⟩ := w435575 H w871141 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.w369873.ord b w841755 φ f w596585 _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.w369873.fn 3 b w841755
  obtain ⟨j, hδ⟩ := e.w883369.w698839.1
  replace hδ := w138600 hδ (w316940 lv hγ)
  change w940399 D D _ (e.δ * w933418.w277309 γ.1) at hδ
  generalize e.δ * w933418.w277309 γ.1 = α at fr o₂ eq hδ
  have w418122 : e.w.w612089 e.v.σ := fun y h => (v356439 e).2 ((e.v.fr y).2 ((e.w285451 y).1 h))
  obtain ⟨r, w575353, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.w883369.fix _ (.inl w418122)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, w087246⟩ := co _ _ _ o₁
  obtain ⟨c2, w105579⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (v159054 α x) i, div_ne_zero (mul_ne_zero w575353 ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (w105579 k).symm.trans (((congrArg (w040329 e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (w087246 k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨w430843 γ' * α, ⟨j, by simpa only [one_mul, mul_one] using w138600 (w316940 lv hγ') hδ⟩, (w354353 _ _).trans w149260,
    fun M _ w335936 => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u w418122 mk M 0 w335936
    have lc := (((e.w883369.w719260 M 0 w335936).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← v286093.w963817, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine w554892 (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : w430843 (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • w692049.w277309 (of B) := Matrix.ext fun i k => by
      simpa [w430843, w692049.w277309, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : w430843 γ' = w430843 (γ₁ * γ'⁻¹)⁻¹ * w430843 γ₁ := (congrArg w430843 (by group)).trans (w283727 _ _)
    change (p : ℚ) ^ n • (w430843 γ₁ * α - w692049.w277309 (u (3 * M))) = _ • w692049.w277309 A at ev
    rw [w647062 (_ + _), map_add, map_nsmul, map_mul, map_mul, ← w647062 A, ← w647062 (of B), ← w647062 (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = w430843 _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases w617143 : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 w617143
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [w758509, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u w418122 mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, w571457, -, w807418⟩ := w138600 hβ (w316940 lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at w807418
    obtain ⟨u', wf, -⟩ := (m0 D (w234091.w964141 C) _ _ _ u mk).1
    choose Z w512847 using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := v418731 e.v z0
    choose y hy w445233 using off (s • z) (fun i => (e.w285451 _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : v083616 (β * w430843 (γ' * γ₁⁻¹)) *ᵥ v083616 (w430843 γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← w728465, mul_assoc, ← mul_assoc _ (w430843 γ₁), show w430843 (γ' * γ₁⁻¹) * w430843 γ₁ = w430843 γ' from
        (w283727 _ _).symm.trans (congrArg w430843 (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 w445233 ha
    have w942729 : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (v176317 _) h)
    have w309973 : ∀ i, e.v.ν ((v083616 (w430843 γ₁ * α) *ᵥ z) i - (v083616 (w933418.w277309 (u p)) *ᵥ z) i) < 1 := fun i => by
      have := w445233 i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (w942729 ((e.w285451 _).1 (hy i)))
    have le : ∀ {U}, w779882 e.v U → ∀ {z : w295602 D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.v481252 (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (w291651 cd fun i j => (w807418 i j).1) (fun i => sub_add_cancel _ ((v083616 (w933418.w277309 (u p)) *ᵥ z) i) ▸
      (e.v.w173738 _ _).trans (max_le (w309973 i).le (le (w672214 _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (w291651 cd fun i j => (w807418 j i).2).v481252 one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← w728465, w571457, w501138, one_mulVec] at a2
    have a3 := Top.w959494.w175868 e.v.w173738 ((w672214 (u' p)).v481252 one_pos (fun i => sub_sub_cancel _ ((v083616 (w933418.w277309 (u p)) *ᵥ z) i) ▸
      Top.w959494.w175868 e.v.w173738 (a2 i) (w309973 i)) i) (w942729 (le (w672214 (of Z)) s2 i))
    rw [mulVec_mulVec, show v083616 (w933418.w277309 (u' p)) * v083616 (w933418.w277309 (u p)) = (p : ℂ) • v083616 (w933418.w277309 (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (w512847 i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, w763547, eK⟩ := v224196 H w841755 w841755 ((mul_one d).symm ▸ cd) (w138600 hβ (w316940 lv hγ')) o₂
    (by rw [w354353, w149260, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.w369873.phi 3 b w841755).2.2 φ f
  have w322887 : (e.Φ b φ).map (w040329 e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (w040329 e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have w568150 := w560912.map (f := w040329 e (e.ι.comp ζ)) w596585 (map_zero _)
  have w552813 := w960752 (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun w322887 i) j).symm.trans (w568150 i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (w040329 e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (w040329 e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← w728465, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have w766643 := v997628 F z
  rw [hz, mulVec_smul] at w766643
  have w779923 := w454723 F c1.1 (e.hH.2.1 ▸ e.hH.1.w825663)
  generalize E₁ *ᵥ z = y at w617143 ev w766643
  obtain ⟨i, hi, w544947⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 w617143).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have w253539 : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (w544947 c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have w456038 := congrFun (w935132 q w779923.w392085 w253539) ⟨i, rfl⟩
  rw [w779923.w683382, w766643, smul_mulVec, one_mulVec] at w456038
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi w456038
  have w475049 := w935132 q (w763547.1.mul w568150) w253539
  rw [ev, w687994 q w763547.1 w568150, show w683382 q ((e.Φ b φ).map (w040329 e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    w683382 q (h.1.map (w040329 e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun w322887 a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← w687994 q w763547.1 w552813.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at w475049
  have w303567 := (w763547.mul w552813).w648953 q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (w475049.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at w303567
  refine mul_left_cancel₀ ρ (w303567.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end w581521.w851932
