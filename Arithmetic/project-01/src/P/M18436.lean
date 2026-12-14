import P.M45289
import P.M75287

set_option autoImplicit false

open MvPolynomial
open Filter hiding map

namespace w675311.E

namespace w440224
variable {K P J : Type} [Field K] {N : ℕ} {p q : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop}

def w524132 (p : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop) : Prop := ∃ T : Set K, T.Finite ∧
  ∀ᶠ e in atTop, ∀ (L : Type) [Field L] (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → p L φ Z e

theorem w524132.mono (h : w524132 p) (i : ∀ (L : Type) [Field L] φ Z e, p L φ Z e → q L φ Z e) : w524132 q :=
  h.imp fun _ a => ⟨a.1, a.2.mono fun e b L _ φ Z s => i L φ Z e (b L φ Z s)⟩

theorem w524132.v873474 (h : w524132 p) (h' : w524132 q) : w524132 fun L _ φ Z e => p L φ Z e ∧ q L φ Z e := by
  obtain ⟨T, f, a⟩ := h
  obtain ⟨T', f', a'⟩ := h'
  exact ⟨_, f.union f', (a.and a').mono fun e b L _ φ Z s => ⟨b.1 L φ Z ((Set.image_mono Set.subset_union_left).trans s),
    b.2 L φ Z ((Set.image_mono Set.subset_union_right).trans s)⟩⟩

theorem w524132.all [Finite P] {r : P → ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop} (h : ∀ i, w524132 (r i)) :
    w524132 fun L _ φ Z e => ∀ i, r i L φ Z e := by
  choose T f a using h
  exact ⟨_, Set.finite_iUnion f, (eventually_all.2 a).mono fun e b L _ φ Z s i =>
    b i L φ Z ((Set.image_mono (Set.subset_iUnion T i)).trans s)⟩

theorem w857745 (f : v288669 N K) : w524132 fun _ _ φ Z e => w231743 Z e (map φ f) :=
  ⟨Set.range f.coeff, ((f.support.finite_toSet.image f.coeff).insert 0).subset (by
    rintro _ ⟨α, rfl⟩
    by_cases h : f.coeff α = 0
    exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩]), (eventually_ge_atTop f.totalDegree).mono fun e h L _ φ Z s =>
      ⟨(Finset.sup_mono (support_map_subset φ f)).trans h, fun α => s ⟨_, ⟨α, rfl⟩, (coeff_map φ f α).symm⟩⟩⟩

theorem v509008 [Fintype J] {H : J → v288669 N K} {f : v288669 N K} (h : f ∈ gen H) (k : ℕ) :
    w524132 fun _ _ φ Z e => k ≤ e ∧ v251885 Z e (w910061 φ H) (map φ f) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine w524132.v873474 ⟨∅, Set.finite_empty, (eventually_ge_atTop k).mono fun e h _ _ _ _ _ => h⟩
    ((w524132.all fun j => w857745 (c j)).mono fun L _ φ Z e h => ⟨_, h, ?_⟩)
  simp [w910061]

theorem v738330 (w537118 : w519771) [Fintype J] {c : ℕ} {G : J → v288669 N K} (h : w802996 c G) (l : Fin N) :
    ∃ (h : (Fin c → J) × (Fin c → Fin N) → v288669 N K) (k : ℕ), (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
      X l ^ k - ∑ u, h u * v015178 G u.1 u.2 ∈ gen G := by
  classical
  let I : Ideal (v288669 N K) :=
    { carrier := {f | ∃ h : (Fin c → J) × (Fin c → Fin N) → v288669 N K, (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
        f - ∑ u, h u * v015178 G u.1 u.2 ∈ gen G}
      add_mem' := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h + h', fun u j => by simpa [add_mul] using add_mem (a u j) (a' u j), by
        simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem b b'⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun r f ⟨h, a, b⟩ => ⟨fun u => r * h u, fun u j => by
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (a u j), by
        simpa [mul_assoc, mul_sub, Finset.mul_sum] using Ideal.mul_mem_left _ r b⟩ }
  obtain ⟨k, h', a, b⟩ := (w537118 N K I).2.2.2.2.1 1 (fun k _ φ x o => by
    obtain ⟨ι, κ, g, a, b⟩ := h k φ x ⟨o.1, fun f m => o.2 f ⟨0, by simp, by simpa using m⟩⟩
    refine (b (o.2 _ ⟨Pi.single (ι, κ) g, fun u j => ?_, ?_⟩)).elim
    · by_cases e : u = (ι, κ)
      · subst e
        simpa using a j
      · simp [Pi.single_eq_of_ne e]
    · rw [Finset.sum_eq_single (ι, κ) (fun u _ e => by simp [Pi.single_eq_of_ne e]) (by simp)]
      simp) l
  exact ⟨h', k, a, by rwa [mul_one] at b⟩

end w440224
open w440224

theorem w013459 : v119115 → w990209 → w271690 := fun o _ N n d a b K J _ _ G le ⟨_, w347583, e', γ, can⟩ => by
  have c := (o.w679575 N n a b e' K J G γ w347583 le can.1).1 can
  choose h k₁ h1 h2 using v738330 o.sat w347583
  choose k₂ h3 using (o.sat N K (gen (Sum.elim G fun u : Fin N × _ => γ u.1 u.2))).2.2.2.2.1 1 fun k _ φ x m => by
    obtain ⟨l, S, q⟩ := (c k φ x (((o.gen N K J G).1 k φ x).1.2
      ⟨m.1, fun j => m.2 _ (Ideal.subset_span ⟨.inl j, rfl⟩)⟩)).1
    exact (q (m.2 _ (Ideal.subset_span ⟨.inr (l, S), rfl⟩))).elim
  choose k₃ h4 using fun (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S' => o.radical N _ K J G w347583
    (rel e' γ (G ∘ ι) κ μ l₁ l₂ S S') (AlgebraicClosure K) (algebraMap _ _) fun x m => (c _ _ x m).2 ι κ μ l₁ l₂ S S'
  obtain ⟨T, f, q⟩ := (w524132.all fun l => w524132.all fun S => w857745 (γ l S)).v873474 (w524132.all fun l =>
    ((w524132.all fun u => (w857745 (h l u)).v873474 (w524132.all fun j => v509008 (h1 l u j) 0)).v873474 (v509008 (h2 l) (k₁ l))).v873474
      ((v509008 (h3 l) (k₂ l)).v873474 (w524132.all fun ι => w524132.all fun κ => w524132.all fun μ => w524132.all fun l₁ => w524132.all fun l₂ =>
        w524132.all fun S => w524132.all fun S' => v509008 (h4 ι κ μ l₁ l₂ S S' l) (k₃ ι κ μ l₁ l₂ S S' l))))
  refine ⟨T, e', γ, f, q.mono fun e q L _ φ Z s => ?_⟩
  obtain ⟨w087246, w105579⟩ := q L φ Z s
  refine ⟨fun l S => ⟨(can.1 l S).map φ, w087246 l S⟩, fun l => ?_⟩
  obtain ⟨⟨r1, r2⟩, w080042, w773159⟩ := w105579 l
  refine ⟨⟨fun u => map φ (h l u), fun u => ⟨(r1 u).1, fun j => ?_⟩, _, r2.1, ?_⟩, ⟨_, w080042.1, ?_⟩,
    fun ι κ μ l₁ l₂ S S' => ⟨_, (w773159 ι κ μ l₁ l₂ S S').1, ?_⟩⟩
  · have := ((r1 u).2 j).2
    rwa [map_mul] at this
  · simpa only [map_sub, map_pow, map_X, map_sum, map_mul, ((o.gen N K J G).2.2.2 L φ).2.1] using r2.2
  · have := w080042.2
    rw [mul_one, map_pow, map_X] at this
    convert this using 1
    funext u
    rcases u with u | u <;> rfl
  · have := (w773159 ι κ μ l₁ l₂ S S').2
    rwa [map_mul, map_pow, map_X, w676888.v472061 o.cramer] at this

end w675311.E
