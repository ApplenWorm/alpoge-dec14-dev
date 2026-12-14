import P.M75804

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 Polynomial Module
open w581521.w397618.w534253 hiding X ext

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem w784233 (R : w583508 r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.w220534 V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (w470140 m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := w479638 (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, w963110] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem w314699 (g : w141995 r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, w861256 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : w861256 r e t) (a : m'.A V ⊤) : Λ ((v536558 r' a).eval₂ χ t) = algebraMap _ _ (((v536558 r' a).map χ).comp (monomial (1 + e) t)) :=
  w122633 (f := Λ.comp ((eval₂RingHom χ t).comp (v536558 r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (v536558 r')) (fun a c => by
      obtain ⟨b, w747348, w583709⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [w167463 (w537502 c), w583709] using (k _ _).1 (w446380 (w537502 w747348)))
    (fun i => by simpa [w702390, mul_assoc] using (k _ _).1 (w867178 (g.1 i) h)) a
theorem w872475 (R : w583508 r) (R' : w583508 r') (g : w141995 r r' χ N) {y : κ'} (h : w861256 r j (χ y)) : w861256 r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := w314699 g k (w466156 1)
  simp only [Int.cast_one, eval₂_at_one, w963110, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := w348245 R' y
  exact w981540 R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem w808087 (R : w583508 r) (R' : w583508 r') (g : w141995 r r' χ N) {e : ℕ} {t : κ} (h : w861256 r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, w861256 r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := w397363 R' ((eval₂RingHom χ t).comp (v536558 r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((w314699 g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← w963110, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [w040173 R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, w560602⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, w560602, q, q]
  simp [w167463 a1, w167463 a2, ← w560602]
  ring
theorem w542260 (G' : w161820 m' V p) (R : w583508 r) (R' : w583508 r') (a : ∀ j, w861256 r 1 (χ (r' (w470140 m' V j)))) (c : ∀ b, w861256 r 0 b → b ∈ χ.fieldRange) :
    w943908 χ.fieldRange ⊤ 1 := w111434.2 (w784233 R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (w446380 (w537502 k))) fun i =>
  (w292884 R' G').elim fun l z => by
    have := mul_mem (c _ (w949073 (w446380 (a := w470140 m V i) (m.w617143 i)) (a l))) (χ.mem_fieldRange_self (r' (w470140 m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : w161820 m V p) (R : w583508 r) {η : κ} (d : w861256 r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (w470140 m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.w220534 V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.w220534 V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.w220534 V ⊤).zero_mem, by rw [(R.1 _).2 (w558391.w891931 z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := w626910.1 ((w389279 c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.w320738 (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine v974137.T.w090660 (IsIntegral.inv (R := k₀) (v974137.T.w566315 fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, w702372, -, w079641⟩ := w382937 O (fun i => r (w470140 m V i)) (w292884 R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (w867178 d (w446380 (a := w470140 m V l) (m.w617143 l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (v536558 r) from RingHom.ext e] at this
  simpa [mul_assoc, w702372] using (w110703 _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (w470140 m V l)))) O
    (w479638 (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) w079641)

theorem w668302 [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : w943908 E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have w915672 := finrank_pos (R := E) (M := κ)
  have w097175 := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have w723876 : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, w097175, w723876⟩
  have w905775 := natDegree_le_natDegree (minpoly.min _ u w097175 w723876)
  rw [← IntermediateField.adjoin.finrank ⟨_, w097175, w723876⟩, natDegree_X_pow_sub_C] at w905775
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ w915672))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have w383179 := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at w383179
  rw [Fintype.card_fin, ← c2] at c1
  have w550517 := Nat.le_of_mul_le_mul_left (w383179.trans (Nat.mul_le_mul_right _ w905775)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans w550517).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ w915672))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem v485831 (w293067 : w507291) (pb : w606014) (bi : w157879) : w028416 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp w423014 φ g H
  have := w127399 G R
  have := Fact.mk G.1
  have w379032 : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, w702372⟩ := w292884 R G, w292884 R' G'
  have u0 := (_root_.map_ne_zero φ).2 w702372
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.w220534 V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.w220534 V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, w747348, w583709⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (w355761 G.1 w747348).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, w583709]⟩
  have dt : w861256 r (p - 1) (r (w470140 m V i) ^ p / φ (r' (w470140 m' V l))) := w949073 (by
    simpa [Nat.add_sub_cancel' G.1.pos] using w116983 (w446380 (r := r) (a := w470140 m V i) (m.w617143 i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := w808087 R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (w446380 (a := w470140 m' V j) (m'.w617143 j))
  choose f hf using w784233 R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (w446380 (w537502 c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (w470140 m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, w861256 r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, w861256 r 1 (χ (r' (w470140 m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (w867178 (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := w205784 G R
  obtain ⟨D, d⟩ := w293067 T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, w861256 r 0 b → ∃ y, w861256 r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := w668302 g.2.1 (u := φ (r' (w470140 m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have w357546 : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (w470140 m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine w784233 R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ w357546 _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (w357546 y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := w872475 R R' g (q ▸ zero_mul p ▸ w116983 k p)
    exact ⟨y, this, w379032 ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, w861256 r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.w220534 V ⊤}) = r '' {a | a.1 ∈ T.w220534 V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, w379032 (q.2.trans (h0 _ (w446380 (w537502 c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.w220534 V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, w379032 ((h0 _ (w446380 (w537502 c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : w141995 r r' χ 1 := ⟨h1, w542260 G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, w010263, w507880, w742904⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp w423014 χ g1
  obtain ⟨χ', e'⟩ := w808087 R R' g1 w507880 w010263
  have e0 : ∀ y, w861256 r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (w470140 m' V j)) = θ * χ (r' (w470140 m' V j)) := fun j => by
    rw [e' 1 _ (w446380 (a := w470140 m' V j) (m'.w617143 j)), pow_one, mul_comm]
  have w450000 : ∀ y, w861256 r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have w456038 : ∀ j, w861256 r 1 (χ' (r' (w470140 m' V j))) := fun j => e1 j ▸ w867178 w507880 (h1 j)
  have g2 : w141995 r r' χ' 1 := ⟨w456038, w542260 G' R R' w456038 fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' w450000⟩
  simp only [← e1] at w742904
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, w111434.1 g2.2.1⟩).symm
  have w136914 : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, w512593, w305028, w449444⟩ := bi T m' m V p κ' κ r' r G' G R' R can w423014 cp ψ.toRingHom ⟨fun i => w872475 R R' g2 ((w136914 _).symm ▸
    w446380 (m.w617143 i)), w111434.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace w449444 : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (w470140 m V i)) := fun i => by simpa only [map_mul, w136914] using (w449444 i).map χ'
  refine ⟨χ', g2, w450000, w742904, fun i => (w110703 _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 w512593) (r _)]
  refine mul_mem (const G R (w499180 R g2 w305028) (fun i => (w110703 _).2 fun O o => (w110703 _).1 (w449444 i) O fun a => ?_) O fun a c => ?_)
    ((w110703 _).1 (w449444 i) O o)
  · have := w479638 (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((w110703 _).1 (w742904 j) O o) (one_mem _)) a
    rwa [eval₂_at_one, w963110] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end w581521.v169275.P
