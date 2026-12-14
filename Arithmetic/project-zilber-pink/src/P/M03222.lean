import P.M97337
import P.M32929
import P.M75305

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.A
open Matrix Complex PadicInt
open w692049 (w793557)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem w223935 (v : w793557 p) {σ : w509195} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem w370625 (w133875 : w194293) (u : w938593 p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (w133875 p u a h2).2 ((w133875 p u a h2).1 fun _ s => w223935 u.v s.1 ha) (w223935 u.v (fun a => (u.v.fr a).1) ha)
theorem w642268 {D : w063846} {C : D.v410370} {u : w938593 p} {w : w933418.v921748 p} (e : w353565 u w) {y : w295602 D.n ℝ} (g : w306800.w767388 C u.v y) : w933418.w605271 w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : w692049.v558972 C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (v269580 e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev w344779 (p : ℕ) [Fact p.Prime] : w509195 →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem w603272 (σ : w509195) : w855840 σ (w344779 p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem w269544 {σ : w509195} {z : ℤ_[p]ˣ} (h : w855840 σ z) : z = w344779 p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (w603272 σ i _ r.pow_eq_one))))
def w443571 (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : w509195) : w427199 n ℤ_[p] := diagonal fun _ => (w344779 p σ ^ w).1
theorem v784864 (u : w938593 p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.w123946 {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem w872115 (u : w938593 p) (w : ℤ) : u.v208099 ∅ (w443571 p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [w443571], fun σ _ τ _ => by
    simp [w443571, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, v784864 u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (w344779 p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← w603272 σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (w344779 p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (w344779 p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (w344779 p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (w344779 p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, w443571, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : w938593 p → (w509195 → w427199 n ℤ_[p]) → w427199 n ℂ} (s : w476154 S) (u : w938593 p) {ρ : w509195 → w427199 n ℤ_[p]} (r : u.v208099 ∅ ρ) (P : w427199 n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (v729306 (ρ σ)).map u.j = u.j (w344779 p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.w358394 u ∅ ρ _ _ r (w872115 u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, v729306, w443571, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (w344779 p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (w344779 p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (w872115 u w) fun σ _ z c => by rw [w269544 c]; rfl, smul_eq_diagonal_mul]
theorem w314679 {D : w063846} {y : w295602 D.n ℝ} (h : y ∈ D.X) : D.v132842 y * D.v132842 y = D.v132842 y ∧ D.v132842 y * D.pm y = 0 ∧ D.pm y * D.v132842 y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.v132842 y = I • D.w046811 y := by
  have c : D.w046811 y ^ 3 = -D.w046811 y := L.w178239 (connectedComponentIn_subset _ _ h)
  have a : D.w046811 y ^ 2 = -(I • D.w046811 y * I • D.w046811 y) := by simp [pow_two, smul_smul]
  have b : I • D.w046811 y * (I • D.w046811 y * I • D.w046811 y) = I • D.w046811 y := by
    rw [← neg_neg (I • D.w046811 y * I • D.w046811 y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [w063846.v132842, w063846.pm, a]
  generalize I • D.w046811 y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem w710418 (w133875 : w194293) (tor : H.w804198) (w127399 : w851932.w969626) (good : w851932.w101002) (w740230 : w315102) (w823946 : w989905) (w754151 : w397094) (cyc : w926943) (S : w911996)
    (w157664 : w380013.w007045 S) (con : w538605 S) : w851953 S := fun D w996693 y k w660186 r w575353 => by
  obtain ⟨g, c, ζ, z, w157664⟩ := w157664 D w996693
  obtain ⟨c', ζ', z', con⟩ := con D w996693
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g w996693
  have le : D.v804134 D.y₀ ≤ g.𝔱 := sInf_le g.w641148.1.2
  have cm : D.w296332 D.y₀ := ⟨g.w641148.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.w641148.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, w413455, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, w314287, w113447⟩ := (good D (S.C D)).1 k y w660186
  haveI := w660186.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := w127399 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have w641148 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have w646542 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have w079641 : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have w166225 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := w157664 p v (by omega) one.1 (fx _ (w646542 _ (.inl rfl)))
  obtain ⟨u, w606797, w198964⟩ := w823946.1 p e.toLoc
  have w857491 : w353565 u e.w := fun x => by rw [w606797]; exact e.w285451 x
  have w510753 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    w370625 w133875 u (by omega) (by rw [w606797]; exact one.2 a ha)
  have w217705 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := w510753 a ha; exact (u.hj b).1
  obtain ⟨w350125, w302158⟩ := w740230 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (w754151 D (S.C D) p w350125 w302158).1 u y ⟨w660186.1, w217705 _ (l1 w660186.2.2.1), fun i j => w217705 _ (l1 (w660186.2.2.2 i j))⟩
  obtain ⟨w930615, t₀, -⟩ := (w754151 D (S.C D) p w350125 w302158).1 u _ ⟨h₀.1, w217705 _ (w079641 h₀.2.2.1), fun i j => w217705 _ (w079641 (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : w930615 = (-ε) • I • v337716 D.y₀ := by
    obtain ⟨-, ρ, mk, w460362, a⟩ := t₀
    obtain ⟨p1, p2, w042049, w182631, w682313⟩ := w314679 h₀.1
    have f := fun σ h => cyc u w606797 w198964 σ h _ _ (w603272 σ) (mk σ h)
    have m1 := fun i j => w510753 _ (w166225 (hK i j).1)
    have w066881 := fun i j => w510753 _ (w166225 (hK i j).2)
    have w247127 := wt w302158 u w460362 _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w187560 := wt w302158 u w460362 _ (-ε) w066881 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, w042049, w182631, mul_one]; module
    have w850106 := wt w302158 u w460362 (1 - D.v132842 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (w066881 i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, w042049, w182631, mul_one, one_mul, zpow_zero]; module
    apply L.w304938 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.w758509, L.w758509]
    rw [sub_mul, sub_mul, one_mul, w247127, w187560] at w850106
    show _ = _ • I • D.w046811 D.y₀
    rw [← w682313]; push_cast at w850106 ⊢
    linear_combination (norm := module) w850106
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w w350125 Q _ y w930615 θ (by omega) (by rw [w606797]; exact one.1) (w510753 _ (w646542 _ (.inr rfl))) w857491 w302158 q ⟨i, ch⟩
      (w642268 w857491 (by rw [w606797]; exact w113447 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, w460362, a⟩ := t
    obtain ⟨x, x1, w838305⟩ := w380013.w288477 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact w302158.loc u {x} ρ Q ⟨v784864 u x1, w460362.2.1, fun σ h τ h' => w460362.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, w747348, w583709⟩ := w460362.2.2.2 η h; ⟨b, w747348, fun σ h => w583709 σ (s h)⟩⟩
      fun σ h => v σ _ (w838305 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end w581521.w245920.A
