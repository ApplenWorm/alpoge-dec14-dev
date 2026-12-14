import P.M88368
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace w581521.w243304.w101995
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : w529675 m} {τ : w213904 T}

theorem w573339 {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : w387077 V A) (a' : w387077 V A') (b : w387077 V B) (b' : w387077 V B')
    (u : w387077 V U) (u' : w387077 V U') (z : w387077 V Z) (z' : w387077 V Z') (h1 : w943200 V (A * B - U)) (h2 : w943200 V (A' * B' - U'))
    (h3 : w943200 V (U * B' * Z - U' * B * Z')) (h4 : ¬ w943200 V (B * B')) : w943200 V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, w387077 V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have w942729 : ∀ G : MvPowerSeries σ V, w943200 V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, w942729] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem w664603 (inj : w256031) (cmp : w720146) : w517581 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c w425014
  have w842588 := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', w497977 s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      w478512 Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(w842588 a).1, fun u b e => (w842588 (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.w067924, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.w067924]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, w425014⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (w470140 m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, w277002, e⟩ := fr (ψ (r (w470140 m V i)))
  obtain ⟨u', b', w334803, e'⟩ := fr (ψ (r (w470140 m V j)))
  have id : ψ (r (w470140 m V i)) * r (w470140 m V j) ^ p = r (w470140 m V i) ^ p * ψ (r (w470140 m V j)) := by
    by_cases z : r (w470140 m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have w456038 := (h3 _).2 _ _ e
  have w475049 := (h3 _).2 _ _ e'
  have w303567 : w943200 V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (w842588 (u * b' * w470140 m V j ^ p - u' * b * w470140 m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have w824431 : ¬ w943200 V (τ (b.1 * b'.1)) := fun z => mul_ne_zero w277002 w334803 ((map_mul r b b').symm.trans ((R.1 _).2 ((w842588 (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at w456038 w475049 w303567 w824431 ⊢
  exact w573339 (h3 (w470140 m V i)).1 (h3 (w470140 m V j)).1 (w842588 b).1 (w842588 b').1 (w842588 u).1 (w842588 u').1 (w842588 (w470140 m V j ^ p)).1 (w842588 (w470140 m V i ^ p)).1 w456038 w475049 w303567 w824431

end w581521.w243304.w101995
