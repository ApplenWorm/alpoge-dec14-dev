module

public import P.M56023
public import P.M91168

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {w229224 : ℕ} {B : ℝ}

def w420236 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)]
    (v : ℕ → w131897 → 𝓞 L) (h : ℕ) : w.W.M.F :=
  w381257 (Finset.range G.n) fun j =>
    if j < h then ℛ.w293067 (a (G.n - j)) (G.w990750 j) (G.X j) else ℛ.w293067 (a (G.n - j)) (w827376 j) fun o => w909024 (w.v072991 1) (w827376 j) (v j o)

def w625435 (w : w178017 L) (c' : ℤ) {q : ℕ} (w829812 : w131897 → w778835 w.D q) : w131897 → 𝓞 L := fun o => (c' : 𝓞 L) * w.w623945 1 w829812 o

def w101480 (G : w865716 (w.v072991 1) w.w809109) {g : w566519} {n R : ℕ} {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : w944255 g n R w501155 ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.w740982 (G.n - G.w023968 k i.1) i.2

def w087194 (w : w178017 L) (G : w865716 (w.v072991 1) w.w809109) (c' : ℤ) {q : ℕ} (w829812 : w131897 → w778835 w.D q) :
    ℕ → w131897 → 𝓞 L :=
  fun j => if j = G.n then w.w623945 1 w829812 else G.small (w625435 w c' w829812) j

theorem w384761 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) (w827376 : ℕ → ℕ)
    [∀ j, NeZero (w827376 j)] (v : ℕ → w131897 → 𝓞 L) :
    w420236 ℛ G a w827376 v 0 = w381257 (Finset.range G.n) fun j =>
      ℛ.w293067 (a (G.n - j)) (w827376 j) fun o => w909024 (w.v072991 1) (w827376 j) (v j o) := by
  simp only [w420236, Nat.not_lt_zero, if_false]

theorem w026325 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) :
    w420236 ℛ G a G.M G.w641148 0 = w854494 ℛ G a := by
  rw [w384761]
  rfl

theorem w492127 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) (w827376 : ℕ → ℕ)
    [∀ j, NeZero (w827376 j)] (v : ℕ → w131897 → 𝓞 L) : w420236 ℛ G a w827376 v G.n = w716325 ℛ G a := by
  unfold w420236 w716325 w381257
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem w118989 {cp : v916385 w.toExt} {p₀ : v921748 L} (S : w379801 w.tov166225 cp p₀) (β : ℝ≥0) (ℛ : v476373 w sc w229224 B)
    (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)] (v : ℕ → w131897 → 𝓞 L) (ε : ℝ)
    (w424931 : ∀ k < G.n, dist (S.v885041 (β • w420236 ℛ G a w827376 v (k + 1))) (S.v885041 (β • w420236 ℛ G a w827376 v k)) ≤ ε) :
    dist (S.v885041 (β • w420236 ℛ G a w827376 v 0)) (S.v885041 (β • w420236 ℛ G a w827376 v G.n)) ≤ G.n * ε := by
  calc dist (S.v885041 (β • w420236 ℛ G a w827376 v 0)) (S.v885041 (β • w420236 ℛ G a w827376 v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.v885041 (β • w420236 ℛ G a w827376 v k)) (S.v885041 (β • w420236 ℛ G a w827376 v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.v885041 (β • w420236 ℛ G a w827376 v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact w424931 k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end w920300.v705012.w552089
