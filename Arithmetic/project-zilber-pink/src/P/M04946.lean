import P.M34195

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w643057
open Matrix w581521.w933418 w128585
open w704916 (w544874 w452882 v463352 w915899 w265173 v654344 w454723 w582664 w911734)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem w937859 {ι : Type} [Fintype ι] (x : ι → B) (c : ι → w427199 N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem w600122 (L : w148367 N) (x : w295602 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem w101144 (g : w427199 N B) (x : w295602 N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem w035768 {ι : Type} [Fintype ι] (c : Fin N → w427199 N B) (z : ι → B) (x : ι → w295602 N B) :
    v654344 c (∑ j, z j • x j) = ∑ j, z j • v654344 c (x j) := by
  simp only [v654344, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem w030529 {c c' : Fin N → w427199 N B} {g : w427199 N B} (h : ∀ x, g * v654344 c x = v654344 c' (g *ᵥ x) * g) (x : w295602 N B') :
    g.map ψ * v654344 (fun i => (c i).map ψ) x = v654344 (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, w035768, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← w101144]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, v654344, w937859] at this
  exact this
theorem v983668 (d : Derivation ℤ B' B') : w084172 ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem w084031 [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : v088177} {P : w544874 A s.N n} {φ : A →+* B} {g : w427199 s.N B}
include ψ in
theorem w805030 (h : w265173 s B) : w265173 s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show w825663 s.L B' = ψ.mapMatrix (w825663 s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem w884072 (h : w452882 P φ g) : w452882 P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (w030529 ψ h.2.1 x).trans (congrArg (fun c => v654344 c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, w544874.ad, v654344, w937859, w454723, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem v187437 {𝒬} (h : v463352 P 𝒬 φ g) : v463352 P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨w884072 ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, w582664, w582664, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem v879687 (de : w951829) (e : w957932 P.t) (o : P.v364617) (d : Derivation ℤ B B) : P.w686899 φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (v983668 φ d)
end
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N p M : ℕ} {H : w692049.w555103 s.N l} {v : v921748 p} {R : Type} [CommRing R]
  (δ : W.w704127 v M R)
structure w053045 (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → w295602 s.N R) : Prop where
  du : w015127 d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, w084172 ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, w915899 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem v929462 (de : w951829) (co : w911734) (A : W.w706838 H N) : ∃ d a, w053045 δ d a := by
  obtain ⟨e, o, u, -⟩ := A.w368920 δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.w779923.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (w805030 δ.φ u) _ δ.iso.1).1 (d j) (v879687 de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, w084172 ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (w035768 (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [w544874.v748064, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), w600122] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : w915899 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨v879687 de e o e', ch ψ _ (v983668 ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (w805030 (ψ.comp δ.φ) u) _ (w884072 ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → w295602 s.N R}
theorem w053045.w994966 [Fact p.Prime] (b : w053045 δ d a₀) {a : w289150 v C s M} {ι : R →+* a.R} (h : v753664 a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (v983668 ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem w704127.w368920 (w337609 : w877933) (A : W.w706838 H N) (δ : W.w704127 v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    w957932 (Subring.inclusion δ.w797567.le ∘ (W.P δ.j).t) :=
  have k := (w337609 _ _ _ (A.w368920 δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.w797567.w368920
  ⟨(k _ _).1.1 δ.w779923.1, ((w337609 _ _ _ e).2.2.2.1 _ _).1.1 δ.w779923.1, e⟩

end w581521.w167885.w643057
