import P.M84321

noncomputable section
namespace w439130.v240138.w491837
open w563048.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w245514 {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem w396552 (f : L) {x y : L} {p q : K[X]} (hp : w388255 f x p) (hq : w388255 f y q) :
    w388255 f (x - y) (p - q) := by
  rw [w388255, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def w587603 (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem w114450 (W : ValuationSubring K) (f x : L) : w587603 W f x = f * x := rfl

theorem w966645 {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem w771417 (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : w130144 W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem w794986 {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, w130144 W.toSubring e x ↔ x ∈ S) : S.FG := by
  have w477261 : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (w771417 W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← w966645 (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [w477261]
  exact Submodule.fg_span (Set.finite_range e)

theorem w831603 {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, w130144 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ w037300 W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : w037300 W f) => V.1.v040221 (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ w037300 W f, V.v040221 w = 0) : w ∈ maximalIdeal W • S := by
  have w944894 : ∀ j, e j ∈ S := fun j => (he _).1 (w771417 W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (w944894 j) V.1 V.2)
    rw [(w503447 V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have w977828 := hS _ (w944894 j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.w574632 ((V.1.above (a j)).2 (ha' j)) w977828]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.w369072,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← w966645 (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (w944894 j)

theorem w613540 {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, w130144 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ w037300 W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : w037300 W f) => V.1.v040221 (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ w037300 W f, V.v040221 (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (w794986 he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (w831603 he hS hli h1 h2)

theorem w715309 {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P w563048 w497977 : Fin d → W[X]}
    (hP : ∀ a, w388255 f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, w388255 f (y * β a) ((w563048 a).map (algebraMap W K)))
    (hPb : ∀ a, w388255 f (z * β a) ((w497977 a).map (algebraMap W K)))
    (w554030 : ∀ a, (P a).map (residue W) = (w563048 a).map (residue W) + X * (w497977 a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, w388255 f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (w563048 a + X * w497977 a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact w396552 f (hP a) (w631460 f (hPa a) (w590490 f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [w554030 a, sub_self]

theorem w468405 {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ w116281 W f n, ∃ P : Fin d → W[X],
      (∀ a, w388255 f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [w523590 K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (w085608 : f ≠ 0) (hfc : ∀ V ∈ w037300 W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ w037300 W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, w388255 f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ w037300 W f, V.v040221 w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ w116281 W f (n + 1)) (hl : ∀ a, ∃ P : W[X], w388255 f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ w116281 W f n ⊔ (w116281 W f n).map (w587603 W f), x - y ∈ w116281 W f (n + 1) ∧ ∀ V ∈ w037300 W f, V.v040221 (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, w573381, w554030⟩ := hT _ (w468405.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, w563048, hPa, w012213⟩ := w468405.1 hu
  obtain ⟨z, hz', w497977, hPb, ev⟩ := w468405.1 w573381
  have w813456 : ∀ a, (P a).map (residue W) = (w563048 a).map (residue W) + X * (w497977 a).map (residue W) := fun a => by
    have := congrFun w554030 a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w012213, ev] at this
    exact this
  obtain ⟨q, hq, w190203⟩ := w715309 β hP hPa hPb w813456
  have hw : x - (y + f * z) ∈ w116281 W f (n + 1) :=
    sub_mem hx (add_mem (w783258 W f w085608 hy) (w043777 W f w085608 hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((w314105 W f).1 hw).2 q hq w190203⟩
  exact Submodule.mem_map.2 ⟨z, hz', w114450 W f z⟩

theorem w438820 {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem w289273 {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (w587603 W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, w130144 W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact w438820 G (w394308 (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, w114450]
      exact G.add_mem (ih y hy) (w438820 G (w551681 (Set.mem_singleton f)) (ih z' hz'))

end w439130.v240138.w491837
