import P.M61892

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.v372819
open w245920 Finset w328453 Matrix
variable {p n : ℕ} [Fact p.Prime] {u u' : w938593 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem w399102 {x : ℤ_[p]} {m : ℕ} : PadicInt.toZModPow m x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]
theorem v005872 {G : Type} [Group G] (ρ : G →* w427199 n ℤ_[p]) (χ : G →* ℤ_[p]ˣ) : ∃ N : ℕ → Subgroup G, Antitone N ∧ ∀ m, (N m).Normal ∧
    (N m).FiniteIndex ∧ ∀ g, g ∈ N m ↔ w536022 ((p : ℝ) ^ (-m : ℤ)) (ρ g - 1) ∧ ‖(χ g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  have : ∀ m : ℕ, ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∀ g, g ∈ N ↔ w536022 ((p : ℝ) ^ (-m : ℤ)) (ρ g - 1) ∧ ‖(χ g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := fun m => by
    haveI : NeZero (p ^ m) := ⟨(pp m).ne'⟩
    refine ⟨(((PadicInt.toZModPow m).mapMatrix.toMonoidHom.comp ρ).prod ((PadicInt.toZModPow m).toMonoidHom.comp
      ((Units.coeHom _).comp χ))).toHomUnits.ker, inferInstance, inferInstance, fun g => Units.ext_iff.trans (Prod.ext_iff.trans
        (and_congr ?_ (by rw [← w399102, map_sub, map_one, sub_eq_zero]; rfl)))⟩
    change (PadicInt.toZModPow m).mapMatrix (ρ g) = 1 ↔ _
    rw [← map_one (PadicInt.toZModPow m).mapMatrix, ← sub_eq_zero, ← map_sub]
    exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => w399102)
  choose N h using this
  refine ⟨N, fun m m' l g v => ?_, h⟩
  have := zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p) (neg_le_neg (Int.ofNat_le.2 l))
  rw [(h _).2.2] at v ⊢
  exact ⟨fun i j => (v.1 i j).trans this, v.2.trans this⟩
theorem v852754 {M : ℕ} (h : M ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℤ_[p]ˣ, ‖w.1 - 1‖ ≤ ε → ∃ v : ℤ_[p]ˣ, v ^ M = w := by
  have o : 0 < ‖(M : ℤ_[p])‖ ^ 2 := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 h)) 2
  refine ⟨_, half_pos o, fun w l => ?_⟩
  obtain ⟨z, q, -⟩ := hensels_lemma (F := (Polynomial.X ^ M - Polynomial.C w.1 : Polynomial ℤ_[p])) (a := (1 : ℤ_[p])) (by
    simpa [norm_sub_rev, Polynomial.derivative_X_pow] using l.trans_lt (half_lt_self o))
  have q' : z ^ M = w.1 := by simpa [sub_eq_zero] using q
  exact ⟨((isUnit_pow_iff h).1 (q' ▸ w.isUnit)).unit, Units.ext q'⟩
theorem v989340 (w057762 : w491011) (fr : w021657) (w384715 : w496632) (h2 : 2 < p) (a : w676963 u e O) (h : w816339 u e t) :
    (∀ x ∈ O, (∀ σ ∈ w517287 u e t, σ x = x) → ∃ j, x ∈ w661631 e (t j) 1) ∧ ∀ (u₀ : w938593 p) (s₀ : O →+* ℂ),
    (∀ x : O, x.1 ∈ e.range ∨ x.1 ∈ Set.range t → s₀ x ∈ u₀.W) → ∀ τ ∈ u₀.G ∅, ∃ g : w413139 u e t,
      (∀ z, w855840 τ z → z = w040329 u e t g) ∧ ∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x' := by
  have k : ∀ x ∈ O, (∀ σ ∈ w517287 u e t, σ x = x) → ∃ j, x ∈ w661631 e (t j) 1 := fun x m f => by
    obtain ⟨_, q⟩ := v144756 a (fun j => Subfield.closure (e.range ∪ {t j, 1} : Set ℂ)) (monotone_nat_of_le_succ fun j =>
      Subfield.closure_le.2 (by
        rintro _ (v | rfl | rfl)
        exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _, one_mem _]))
      fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
    generalize (⨆ j, Subfield.closure (e.range ∪ {t j, 1} : Set ℂ)) = F at *
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ => f σ.toRingEquiv
      ⟨fun f => σ.commutes ⟨_, (q _).2 ⟨0, Subfield.subset_closure (.inl ⟨f, rfl⟩)⟩⟩,
        fun j => σ.commutes ⟨_, (q _).2 ⟨j, Subfield.subset_closure (.inr (.inl rfl))⟩⟩⟩
    exact ((q _).1 y.2).imp fun j => v666667 w057762 fr h2 a h j (one_pow _) m
  refine ⟨k, fun u₀ s₀ w τ m => ?_⟩
  obtain ⟨σ, v, q⟩ := w384715 p u e t O h2 a h s₀ (τ.toRingHom.comp s₀) fun x f => by
    obtain ⟨j, y⟩ := k _ x.2 f
    have l := fun z v => w539601 a h j (one_pow _) (Subring.subset_closure (a := z) v)
    obtain ⟨x', y', q⟩ := (Subring.closure_le (t := (u₀.W.comap s₀).map O.subtype)).2 (fun z v => ⟨⟨z, l z v⟩, v.elim
      (fun v => w _ (.inl v)) (Or.rec (fun v => w _ (.inr ⟨j, v.symm⟩)) fun v => w _ (.inl (v ▸ one_mem _ : z ∈ _))), rfl⟩) y
    obtain rfl : x' = x := Subtype.ext q
    exact (m.2.1 _ ((u₀.hW _).1 y').1).symm
  exact ⟨⟨σ, v⟩, fun z c => J.w269544 (w344779 σ) c O s₀ (fun i ζ y => w539601 a h i y (Subring.subset_closure (.inr (.inr rfl))))
    fun _ x x' y => (q x x' y).symm, fun x x' y => (q x x' y).symm⟩
theorem w553282 (w140793 : w881677) (h2 : 2 < p) (a : w676963 u e O) (h : w816339 u e t) {ρ : w509195 → w427199 n ℤ_[p]} (r : w581013 u e ρ) {ε : ℝ} (ε0 : 0 < ε)
    (N : Subgroup (w413139 u e t)) [nm : N.Normal] [N.FiniteIndex] (l : ∀ g ∈ N, w536022 ε (ρ g.1 - 1)) : ∃ b : Finset ℂ,
    (∀ σ ∈ w517287 u e t, ∀ x ∈ b, σ x ∈ b) ∧ (∀ x ∈ b, x ∈ O) ∧ (∀ g ∈ N, ∀ x ∈ b, g.1 x = x) ∧ ∀ g : w413139 u e t, ¬ w536022 ε (ρ g.1 - 1) →
      ∃ (m k : ℕ) (x y : Fin k → ℂ), (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m := by
  have : ∀ c : w413139 u e t ⧸ N, ∃ (m k : ℕ) (x y : Fin k → O), (∀ g ∈ N, ∀ i, g.1 (x i) = x i ∧ g.1 (y i) = y i) ∧
      ∀ g : w413139 u e t, ↑g = c → ¬ w536022 ε (ρ g.1 - 1) → ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m := fun c => by
    by_cases z : ∃ g : w413139 u e t, ↑g = c ∧ ¬ w536022 ε (ρ g.1 - 1)
    · obtain ⟨g, rfl, z⟩ := z
      obtain ⟨m, k, x, y, v, q⟩ := w140793 p u e t O h2 a h n ρ ε r ε0 _ g.2.1 z
      refine ⟨m, k, x, y, fun g w => v _ g.2.1 (l g w), fun g' w _ => Eq.trans (sum_congr rfl fun i _ => ?_) q⟩
      rw [← mul_inv_cancel_left g g']
      exact congrArg (fun z => _ * (g.1 z - _)) (v _ (g⁻¹ * g').2.1 (l _ (QuotientGroup.eq.1 w.symm)) i).2
    · exact ⟨0, 0, nofun, nofun, nofun, fun g w v => absurd ⟨g, w, v⟩ z⟩
  choose m k x y v q using this
  have f : ∀ w : ℂ, (∀ g ∈ N, g.1 w = w) → (Set.range fun g : w413139 u e t => g.1 w).Finite ∧ ∀ g ∈ N, ∀ g' : w413139 u e t, g.1 (g'.1 w) = g'.1 w :=
    fun w z => ⟨(Set.finite_range fun c : w413139 u e t ⧸ N => c.out.1 w).subset (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨d, y⟩ := QuotientGroup.mk_out_eq_mul N g
      exact ⟨g, (congrArg (·.1 w) y).trans (congrArg g.1 (z _ d.2))⟩), fun g y g' =>
      (congrArg (·.1 w) (show g * g' = g' * (g'⁻¹ * g * g') by group)).trans (congrArg g'.1 (z _ (nm.conj_mem' _ y _)))⟩
  have f1 := fun c i => f _ fun g w => (v c g w i).1
  have f2 := fun c i => f _ fun g w => (v c g w i).2
  refine ⟨(Set.finite_iUnion fun c => Set.finite_iUnion fun i => (f1 c i).1.union (f2 c i).1).toFinset, ?_, ?_, ?_,
    fun g z => ⟨_, _, _, _, fun i => ?_, q _ g rfl z⟩⟩ <;> simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
  · rintro σ w _ ⟨c, i, ⟨g, rfl⟩ | ⟨g, rfl⟩⟩
    exacts [⟨c, i, .inl ⟨⟨σ, w⟩ * g, rfl⟩⟩, ⟨c, i, .inr ⟨⟨σ, w⟩ * g, rfl⟩⟩]
  · rintro _ ⟨c, i, ⟨g, rfl⟩ | ⟨g, rfl⟩⟩ <;> exact w329744 a g.2.1 (Subtype.prop _)
  · rintro σ w _ ⟨c, i, ⟨g, rfl⟩ | ⟨g, rfl⟩⟩
    exacts [(f1 c i).2 σ w g, (f2 c i).2 σ w g]
  · exact ⟨⟨_, i, .inl ⟨1, rfl⟩⟩, _, i, .inr ⟨1, rfl⟩⟩

end w581521.w476154.v372819
