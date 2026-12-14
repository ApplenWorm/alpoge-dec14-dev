import P.M63161
import P.M87340
import P.M85176
import P.M02019
import P.M87200
import P.M77839

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w253274
open w581521 Matrix MvPolynomial w399838.K
open w810138 (w478944)
open w569026.w725121 (w484330 w441847)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem w020604 (g : w265480 F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (w693945.up h l).trans (g.le R)
theorem w659934 {α : Type} [v405338 ℂ α] (l : 1 ≤ R) (i) : w671894 R fun x : α => v405338.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := w864701) (P.co (P.w393698 l) i) (P.w220534 (b := (0 : ℂ)) fun _ => w060607.w031921 l) w' x' w x (P.w203570 e) z)
theorem w719139 (B : w524132 R) {x : σ → ℂ} {y : τ → ℂ} (h : w119390 R x) (h' : w119390 R y) : w119390 (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨w253539, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 w253539
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact w203318 (w060607.w722621 (h _) (h' _) (P.v224196 B)) (w060607.w461592 B)⟩
theorem w743099 {n m : ℕ} (B : w524132 R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : w599178 R α) (h : w436018 ℝ R y) (h' : w436018 ℝ R z) :
    w436018 ℝ (A 1 (A 1 (A 1 R))) (w343542 α *ᵥ y + z) := fun i => by
  have u : w123946 (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := w203318 (w060607.w430289 ((Finset.card_fin n).le.trans (w693945.v381367 l)) fun k _ =>
    w203318 (w060607.w722621 (P.w174985 (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.v224196 B)) (w060607.w461592 B)) (w060607.w461592 (w693945.w641148 B))
  have v : w123946 (A 1 (A 1 R)) (z i.1) := w203318 (h' i) (w693945.v381367 (w693945.v381367 le_rfl))
  exact w203318 (w060607.w467931 u v (P.v224196 (w693945.w641148 (w693945.w641148 B)))) (w060607.w461592 (w693945.w641148 (w693945.w641148 B)))
section
variable [Fintype σ] [Fintype τ]
theorem w141647 : v811181 ℂ (σ → ℂ) = Fintype.card σ := by
  unfold v811181
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem w738066 : v811181 ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold v811181
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem w041840 (B : w524132 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : w671894 R C) (z : w671894 R Z) :
    w671894 (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := w738066.le.trans l
  have w087246 : w704041 ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.w393698 (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.v224196 B) (Sum.inl i)
  have w105579 : w704041 ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), w060607.w172116 (w060607.w234773 n (w060607.w913296 (P.v224196 B) _) (w060607.w913296 (P.v224196 B) _)
      (P.v224196 B)) (w060607.w461592 B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := w933837 (P.w358484 n (w141647.le.trans ((Nat.le_add_right _ _).trans l)) (P.v224196 B) w087246 c) (w693945.v381367 (j := 1) (w060607.w461592 B))
  have d2 := w933837 (P.w358484 (w693945.v381367 n) (w693945.v381367 (w141647.le.trans l')) (P.v224196 (w693945.w641148 B)) w105579 (w933837 z (w693945.v381367 le_rfl))) (w060607.w461592 (w693945.w641148 B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => w659934 (α := (σ → ℂ) × (τ → ℂ)) (P.v224196 (w693945.w641148 (w693945.w641148 B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem v439092 (w156992 : w270881) (w283547 : w177890) (F : ℕ → ℕ) (g : w265480 F) : w731612 F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, w579066, w085608, -, full⟩ := bs
  have w858269 : w524132 B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := w157467 (w441847 (D := D) l.1 l.2.1) (w020604 g (w693945.w857491 (j := 1) w858269 (w693945.v381367 l.2.2) (w693945.w857491 (j := 0) w858269 (w693945.v381367 n1) (w693945.w220534 w858269 (by decide)))))
  have u := w963061 g
  have w780697 : B ≤ F (F B) := (u _).trans (u _)
  have w801816 : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have w643057 : w524132 (F (F B)) := le_trans w858269 w780697
  have e1 : W.v426578 D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans w780697))
  have e2 : w ≤ F (F B) := le_trans (by omega) w780697
  have w485701 : F (F B) * (w + 1) ^ W.v426578 D * (W.v426578 D + 1) ^ W.v426578 D ≤ A (3 + 1) (F (F B)) :=
    w693945.v665522 w643057 (w693945.v665522 (j := 2) w643057 (w693945.v381367 le_rfl) (w693945.w857491 (j := 1) w643057 (w693945.ad (j := 0) w643057 (w693945.v381367 e2) (w693945.w220534 w643057 (by decide))) (w693945.v381367 e1)))
      (w693945.w857491 (j := 2) w643057 (w693945.ad (j := 1) w643057 (w693945.v381367 e1) (w693945.w220534 w643057 (by decide))) (w693945.v381367 e1))
  have Z := w933837 (w283547 D (D.w499190 M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | w145145 D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans w643057 ((u _).trans w801816)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (w780697.trans ((u _).trans w801816))))
    ((w020604 g w485701).trans w801816) le_rfl (fun i => w484330.2 (w085608 i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (w156992 D M w (Fin r) θ l.1 l.2.1 w579066 ⟨w085608, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (w780697.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.w345994 (F (F (F B))) (hB.le.trans (w780697.trans (u _))) _ _
      (w020604 g (w693945.v665522 w643057 (w693945.v381367 e2) (hj.trans w485701))) f (w157467 L ((u _).trans (u _))) sf h) ((w020604 g le_rfl).trans (w429721 g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.w344779 y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := w659934 (α := Fin r → ℂ) ((P.v224196 w858269).trans (w429721 g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (w228282.w145791 q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem w820814 (lv : w581521.F.w249175) (ho : v568754.w444342) (nu : v568754.w181703) (cl : w447711) (F : ℕ → ℕ) (g : w265480 F) : w188174 F :=
  fun ld cn D D' α z M' R sd w020741 l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, w599050, q0, w770129, G⟩ := ld D D' α z M' R sd w020741 l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, w579066, w085608, -, full⟩ := bs
  obtain ⟨⟨w942810, b', -⟩, -, w176980, -, -⟩ := bs'
  have w234606 := w441847 (D := D) l.1 l.2.1
  have w379032 : Γ.relIndex (D.w499190 M) ≠ 0 := fun e => w599050.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right w234606.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right w234606.1 w599050.2.1.ne').trans w599050.2.2
  have u := w963061 g
  have w656764 := u R
  have w991243 : R ≤ F (F (F R)) := w656764.trans ((u _).trans (u _))
  have w287050 : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have w976103 : R ≤ F^[9] R := w429721 g (j := 0) (by decide) R
  have B : w524132 (F R) := le_trans sd.1 w656764
  have w128421 : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := w693945.v381367
  have L : w926680.w816164 D (Γ ⊓ D.w499190 M) (F (F R)) := ⟨inf_le_left.trans w599050.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero w599050.2.1.ne' w234606.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (w020604 g (w693945.v665522 (j := 2) B (w128421 w599050.2.2) (w234606.2.2.trans (w693945.w857491 (j := 1) B (w128421 (l.2.2.trans w656764))
      (w693945.w857491 (j := 0) B (w128421 (sd.2.1.1.trans w656764)) (w693945.w220534 B (by decide)))))))⟩
  obtain ⟨d, hd, w485701⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.w499190 M) + w * (Γ.relIndex (D.w499190 M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, w693945.ad B (w693945.w220534 B (by decide)) (w693945.ad (j := 2) B (w693945.v665522 (j := 1) B (w693945.v665522 (j := 0) B (w128421 (by omega)) (w128421 (by omega))) (w128421 m1))
      (w693945.v665522 (j := 1) B (w128421 (by omega)) (w693945.v665522 (j := 0) B (w128421 m1) (w128421 (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact w020604 g (w693945.v665522 (j := 0) sd.1 (w693945.v381367 (by omega)) (w693945.v381367 (by omega)))
  have Z := w933837 (cl _ (Fin r × Fin r') {y | w145145 D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (w343542 α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (w991243.trans w287050)) (rr.trans ((u _).trans ((u _).trans w287050))) ((w020604 g w485701).trans ((u _).trans w287050))
    fun y h => (w719139 (le_trans sd.1 (w991243.trans ((u _).trans (u _)))) ((v _ w991243 y h).mono (u _)) (v' _ (w991243.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, w830404 mp.lie mp.w481399 h.1.2⟩, w914524 (w743099 (le_trans sd.1 w991243) (sd.2.1.1.trans w991243) (w412931 sα w991243) h.2 (w914524 sz w991243))
        (w020604 g (j := 1 + (1 + 1)) (by rw [w693945.w400815, w693945.w400815]))⟩)).mono (w020604 g le_rfl))
    ((w020604 g le_rfl).trans (w429721 g (j := 7) (k := 9) (by decide) R))
  have E := w933837 (w041840 (le_trans sd.1 w976103) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (w429721 g (j := 1) (by decide) R)) C Z)
    ((w020604 g w693945.w400815.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (w429721 g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := w899907 (S := w891629 (Γ ⊓ D.w499190 M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (w343542 α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := w029398 w085608 h₁ rfl
          have a' := w484330.1 (g2 (w' * j) _ (w029398 w176980 h₂ (by ring)))
          ⟨mul_mem (s := v568754.w457948 D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have w437510 := hj.trans w485701
      have := Q.w345994 (F (F R)) (w656764.trans (u _)) _ _ (w020604 g (w693945.ad (j := 6) B (w693945.v665522 (j := 5) B (w128421 (by omega)) (w693945.v665522 B w437510 (w128421 (by omega))))
        (w693945.v665522 (j := 5) B (w128421 (by omega)) (w693945.v665522 B (w128421 (by omega)) w437510)))) _ L (w484330.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((w228282.w145791 hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := v037707 lv ho nu (t := fun y => θ' (w343542 α *ᵥ y + z)) (k := k * w') w379032 w579066 q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => w484330.1 (h.2.2 w' _ (w029398 w176980 p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, w873201, w973590⟩ := (b.sep x hx _ (v568754.w893910 lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, v568754.w893910 lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero w873201), s0, by rw [w973590, mul_smul, inv_smul_smul₀ w873201]⟩
end w399838.w561525.w253274
