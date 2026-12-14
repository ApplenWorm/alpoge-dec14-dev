module
public import P.M33697
public import P.M31829
public import P.M30170

@[expose] public section

noncomputable section
namespace w439130.v875870.w370858
open w439130.v875870 w439130.v875870.w667230 w439130.V Module

variable {k : Type} [Field k] {V : w667230 k}

variable [NumberField k]

theorem w466744 (hP : w801004) (hE : w572412) (hD : w945519) (hC : w478902)
    (A : V.v211053) {y : V.K} (hy : Transcendental (w705298 A) y) : ¬ A.w898903 := by
  rintro ⟨c, hc, w450980⟩
  obtain ⟨q, s, 𝒜, -, w214820⟩ := hE k V Unit fun _ => A
  choose a ha using w214820 ()
  obtain ⟨C, w155199⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (w782463 hD 𝒜) (v685085 𝒜)
  set n := V.dim
  obtain ⟨m, w371883, hmM⟩ :=
    (w450980.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [w556487] at w371883
  have hm : 0 < m := by omega
  have w944736 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (v124024 A m) := by exact_mod_cast hpos.trans_le w371883
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (v124024 A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (v124024 A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (v124024 A m)).linearIndependent.map' (v124024 A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.w884518 m (f i) := fun i => (Module.finBasis k (v124024 A m) i).2
  have hind := w808404 A hm f hf hs hy
  have hbound := w155199 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => w759254 A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have w019518 : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right w371883 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := w019518
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end w439130.v875870.w370858
