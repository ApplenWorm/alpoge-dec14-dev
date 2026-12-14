import P.M52267
import P.M23170

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
section
variable {n l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l}
theorem w951185 (σ : w476069.Std H) (F : Type) [Field F] [CharZero F] : w476069.w161820 H F :=
  σ.w113447 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem w790433 (σ : w476069.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : w427199 n F} (h : g ∈ w476069.G H Λ A) :
    g⁻¹ ∈ w476069.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (w951185 σ F).w086024 h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem w303071 {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : w427199 n R} (h : g ∈ w476069.G H Λ A) : g.map φ ∈ w476069.G H Λ A' :=
  (sup_le (w476069.w935568 fun ν u a b => Submonoid.mem_comap.2 ((w476069.w956639 φ ν u).symm ▸ w476069.w202949 (w476069.w553200 ν (hA _ a) (hA _ b))))
    (w476069.w185369 fun i a b x c => Submonoid.mem_comap.2 ((w476069.w124579 φ h2 i x).symm ▸ w476069.w808477 a b (hA _ c))) :
      w476069.G H Λ A ≤ (w476069.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : w427199 n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : w427199 n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : w427199 n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.w285451 _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.v269580.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.v269580.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.w285451 _).1 (h i k))).trans_lt (h' k j))
theorem Loc.v885041 (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.v224196 (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.v885041 ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.w285451 _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.v500975 (e : Loc p) (n : ℕ) : ∃ f : w427199 n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.w285451 _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.v269580.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.v269580.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P : w300491 e}
theorem w734951 (η η') : (P.v475459 η).v475459 η' = P.v475459 (η * η') := congrArg (w300491.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem w560685 : P.v475459 1 = P := congrArg (w300491.mk P.y · P.E) (Matrix.mul_one _)
theorem w943848 (g g') : (P.v099498 g').v099498 g = P.v099498 (g * g') := congrArg (w300491.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem w819142 : P.v099498 1 = P := congrArg (w300491.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem w588642.v569334 (w597550 : E.w102596 D) {c x h} (a : w588642 P c x h) (u : IsUnit h) {α : w427199 D.n ℚ} (k : P.E * w933418.v083616 α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, w694113⟩, -, E₀, on, w033666⟩ := a
  have h1 : E₀ * w933418.v083616 (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← w033666, Matrix.mul_assoc,
      show w933418.v083616 (β * α - β) = w933418.v083616 (β * α) - w933418.v083616 β from map_sub (Rat.castHom ℂ).mapMatrix _ _, w728465, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, w694113, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (w597550 (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => w933418.v083616 (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [w046811, ad, v337716, w729349, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem v343061 (grp : w993993) (red : w883958) (w042884 : w049651) (w165869 : w874511) (w763651 : w937554) : w275580 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, w042884⟩ := w042884 D C g w996693
  obtain ⟨w905775, -, w165869⟩ := w165869 D C g w996693
  refine ⟨c1 + c2 + w915672 + w905775 + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, w513058, w391106, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, w080042⟩ := red p e eg (by omega)
  obtain ⟨n1, w570428⟩ := w042884 p e eg (by omega)
  replace w165869 := w165869 p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at w165869
  have σ := e.hH.1
  have w136914 : ∀ a ∈ e.w611110, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.w611110, v035323 (P.v475459 η) P → ∃! j, j ∈ w476069.G e.H ⊤ ⊤ ∧ w625294 (P.v475459 η) (P.v099498 j) := fun η a r =>
    let ⟨_, m, _⟩ := (w570428 _ _ _ m0).2.2.1 η a
    ((w570428 _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, v568754 P η j → v568754 P η' j' → v568754 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, w734951 (P := P) _ _ ▸ w943848 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, v568754 P η j → v568754 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.v761929 P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := w391106
    exact ⟨w513058.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [w734951, w734951, w136914 _ s'.1, w560685] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (w080042 _ _ _ _ a).1 _ m
    obtain ⟨k, -, w456038, w475049⟩ := (w080042 _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (w475049 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [w475049, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.v569334 (w763651 D _ w996693 e.w641148).1 u e2, w410623, Matrix.one_mul, show (P.v475459 _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (w136914 _ s'.1), Matrix.mul_one]
  · have hγ := w892388 (e := e) w513058
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (w570428 _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((w570428 _ _ _ m).2.2.2.2.1 _ _ _ ((w570428 _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have w215264 : j ∈ w476069.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (w790433 σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (w790433 σ hW).1
    have w266638 : j.map e.σ = j := by
      have h1 := ((((w165869 _).2 _ (((w165869 P).2 _ w391106).2.1 η s.1)).1 _ _ (((w165869 P).2 _ w391106).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [w734951, w734951, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, w136914 _ hγ, Matrix.mul_one,
        show ((P.v475459 γ).v099498 _).v475459 γ⁻¹ = ((P.v475459 γ).v475459 γ⁻¹).v099498 _ from rfl, w734951, w136914 _ hγ, w560685] at h2
      exact un ⟨s.1, w303071 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have w857491 : ∀ m : ℕ, v568754 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ w476069.G e.H ⊤ e.W.toSubring, e.I g := fun g h => w476069.w740360 (e.v224196 (by omega)) h
    obtain ⟨f, hf⟩ := e.v500975 e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have w334453 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w266638)
    have h3 := Loc.S.mul (I _ (w790433 σ (pow_mem w215264 i'.1)).1) (hf _ _ ((I j w215264).pow _) ((I j w215264).pow _) (w334453 _) (w334453 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (w790433 σ (pow_mem w215264 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨w215264, w266638, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), w857491 m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [w266638] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (w790433 σ w215264).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end w581521.w380013
