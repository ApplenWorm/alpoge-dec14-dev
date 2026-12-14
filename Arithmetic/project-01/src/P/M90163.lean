module
public import P.M90009

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w273462
open MvPolynomial Matrix w439130.w056416 Complex

private theorem w285789 {g M : ℕ} (p : w144373 g) (c : w935068 g M) (t : w594081 g) :
    w999892.v080867 p (w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M c)) =
      t.elim (w667951 M (w144437 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * w970752 {q.1.1, q.1.2} M (w144437 p.1) 0 c := by
  rw [w252331, Derivation.leibniz, w257698]
  cases t with
  | none =>
    rw [w671088, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show w970752 0 M (w144437 p.1) 0 c = w667951 M (w144437 p.1) c
    rw [w667951, w639509]
  | some q =>
    rw [w360144, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * w970752 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (w144437 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * w970752 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (w144437 p.1) 0 c
    ring

private theorem w274589 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := w698377 N w j
  have h₂ := w698377 N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem w123371 : w375330 := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨w950310, w644369⟩ : ∃ w950310 : w935068 g M → w034115 g,
      ∀ c, w950310 c = w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, w879685 g t (T.ρ (X (.inl c))) =
      algebraMap (w034115 g) (w951984 g) (w950310 (T.w693887 c)) := fun c => by
    rw [T.w527834, w644369]
    exact w439130.w056416.Derivation.w369206 _ _
  obtain ⟨PB, w982678⟩ : ∃ PB : w935068 g M → (w209312 T R U).E → (w209312 T R U).E → w034115 g,
      ∀ a e e', PB a e e' = ∑ c, w260583 R a e e' c * w950310 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (w209312 T R U).E), (w209312 T R U).v137121 (fun l => T.ρ (X l)) a
      (fun l => w879685 g t (T.ρ (X l))) e e' =
        algebraMap (w034115 g) (w951984 g) (PB (T.w693887 a) e e') := by
    intro a e e'
    rw [w982678, map_sum, ← Equiv.sum_comp T.w693887]
    unfold w303889.v137121
    exact Finset.sum_congr rfl fun c _ => by
      rw [← w512148, w088661 T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have w813688 : ∀ (p : w144373 g) (a : w935068 g M) (e e' : (w209312 T R U).E),
      w999892.v080867 p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * w667951 M (w144437 p.1) a ^ 2 *
          (v049955 (w144437 p.1) e q.1.1 * v049955 (w144437 p.1) e' q.1.2 +
            v049955 (w144437 p.1) e q.1.2 * v049955 (w144437 p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : w137641 (w144437 p.1) := p.2
    have w467552 := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (w935068 g M) => o.elim (w794249 M)
        (w667951 M (w144437 p.1))) (R a e e' c) * w667951 M (w144437 p.1) c = 0 := w467552.1
    have h₂ : ∀ j k, 2 ^ g * w667951 M (w144437 p.1) a ^ 2 *
        (v049955 (w144437 p.1) e j * v049955 (w144437 p.1) e' k +
          v049955 (w144437 p.1) e k * v049955 (w144437 p.1) e' j) =
        ∑ c, aeval (fun o : Option (w935068 g M) => o.elim (w794249 M)
          (w667951 M (w144437 p.1))) (R a e e' c) * w970752 {j, k} M (w144437 p.1) 0 c := w467552.2
    rw [w982678, map_sum]
    have w220495 : ∀ c, w999892.v080867 p (w260583 R a e e' c * w950310 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M (w144437 p.1)))
          (R a e e' c) * w999892.v080867 p (w950310 c)) := fun c => by
      rw [map_mul, w674539 hR p a e e' c, mul_assoc]
    simp only [w220495]
    simp only [w644369, w285789, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply w368248
    intro p
    rw [w813688, w813688]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : w252331 M (T.w693887 b) ^ 2 * PB (T.w693887 a) e e' = w252331 M (T.w693887 a) ^ 2 * PB (T.w693887 b) e e' := by
      apply w368248
      intro p
      simp only [map_mul, map_pow, w130428]
      rw [w813688, w813688]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (w034115 g) (w951984 g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.w527834, T.w527834]
    exact h
  ·
    let w633036 : w144373 g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => v049955 (w144437 p.1) (E₀ i) j
    have w500772 : ∀ (p : w144373 g) j, w652013 M (w144437 p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((w633036 p).updateRow j fun k => v049955 (w144437 p.1) e k).det := by
      intro p j
      unfold w652013
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show w970752 {k} M (w144437 p.1) 0 (Function.update E₀ i e i).1 =
          w970752 {k} M (w144437 p.1) 0 e.1
        simp
      · show w970752 {k} M (w144437 p.1) 0 (Function.update E₀ j e i).1 =
          w970752 {k} M (w144437 p.1) 0 (E₀ i).1
        simp [h]
    have hB : w829896 M (Subtype.val ∘ E₀) * PB (T.w693887 a) e e' =
        ∑ j, w829896 M (Subtype.val ∘ Function.update E₀ j e) * PB (T.w693887 a) (E₀ j) e' := by
      apply w368248
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, w108016, w500772, w813688]
      have hA : w652013 M (w144437 p.1) (Subtype.val ∘ E₀) = (w633036 p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := w274589 (w633036 p) (fun k => v049955 (w144437 p.1) e k)
          (fun k => v049955 (w144437 p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (w633036 p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * w667951 M (w144437 p.1) (T.w693887 a) ^ 2 *
                (v049955 (w144437 p.1) e q.1.1 * v049955 (w144437 p.1) e' q.1.2 +
                  v049955 (w144437 p.1) e q.1.2 * v049955 (w144437 p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * w667951 M (w144437 p.1) (T.w693887 a) ^ 2))) *
              ((w633036 p).det * (v049955 (w144437 p.1) e q.1.1 * v049955 (w144437 p.1) e' q.1.2 +
                v049955 (w144437 p.1) e q.1.2 * v049955 (w144437 p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [w633036, of_apply]; ring
    have h := congrArg (fun z => (T.c : w951984 g) * algebraMap (w034115 g) (w951984 g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (w209312 T R U).E, aeval (fun l => T.ρ (X l)) ((w209312 T R U).D E) =
        T.c * algebraMap (w034115 g) (w951984 g) (w829896 M (Subtype.val ∘ E)) := fun E => by
      rw [← w512148]
      exact T.w091052 _
    simp only [w303889.v412643, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end w439130.w611278.w960669.w273462
