module

public import P.M02262
public import P.M00904
public import P.M07105

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : w892357} {D w886607 X Λ R : Type} [Fintype D] [Fintype w886607] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : w227138 D w886607 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : w227138 D w886607 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877}

private lemma w711402 {z : ℕ} [Fact (2 ≤ z)] : w943200 z (1 + 8) (Fin z × Fin 8) :=
  w943200.fin.v227210 ((w943200.w220534 (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (w161820 D w886607 × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : w161820 D w886607)
def v923614 (j : Fin z) : w559729 := fun b => ω (bit ((g, o), j) b)
def v665522 : w236054 :=
  (w377696 (n · · ω) o g, fun row =>
    o097893 (w394176 row (w910061 (w377696 (n · · ω) o g)) fun j => v775217 (v923614 bit o ω g j)))
def w797592 : ℕ :=
  o097893 fun j : Fin z => j < w910061 (w377696 (n · · ω) o g) ∧ (v775217 (v923614 bit o ω g j)).isRight

variable {n} {Γ : v479324 (Fin z) z}
lemma w500362 (hn : ∀ k o, w300739 Γ c (n k o)) :
    w300739 Γ (card (w161820 D w886607) * (14 * c + 1400 + 2) + (14 * c + 1400)) (v665522 n bit o) := by
  refine w300739.v361912 fun g => ?_
  have hl := (hn (v994369 g) o).v908891 (hn (v357555 g) o)
  refine ((hl.v908891 (w300739.v361912 fun row : Bool => hl.w469410 (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < w910061 s ∧ t.2 < w307730 row (v775217 b))
    w711402)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def w305149 (π : D → Equiv.Perm X) (cl : w227138 D w886607 → Bool → Fin 𝒜.z → Λ)
    (n : w227138 D w886607 → X → (R → F) → ℕ) (bit : (w161820 D w886607 × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877)
    (ω : R → F) (a : X × w084172 D w886607 → Λ → 𝒜.W) : w654877 :=
  v777704 (w433116 π cl (n · · ω) a) * ∏ g, ∏ o, w008801 (𝓦 := 𝒜.w020218) ψ (w910061 (w377696 (n · · ω) o g))
    (w383179 cl g (w377696 (n · · ω) o g)) (fun j => v775217 (v923614 bit o ω g j))
    (∀ j : Fin 𝒜.z, w015331 (j < w910061 (w377696 (n · · ω) o g)) (v923614 bit o ω g j))
    fun v => a (w908756 π g v o)

abbrev w980239 {U : Type} (w501155 : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim w501155 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma v891008 {w501155 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877}
    (ok : 𝒜.v364617) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, w279396 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : v162585 𝒜.P 𝒜.k 𝒜.f w501155 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × w084172 D w886607) * 𝒜.Γ.v115716 c ≤ 𝒜.nb) (h3 : card ((w161820 D w886607 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V fun ω (a : X × w084172 D w886607 → Λ → 𝒜.W) =>
      v777704 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (w855738 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (w855738 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', v162585 𝒜.P (𝒜.k + 1) 𝒜.f (w980239 (U := (w161820 D w886607 × X) × Fin 𝒜.z) w501155 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      v568754 (𝒜.next 1) c N (w767388 𝒜.σ₁ (w980239 w501155 (𝒜.P.i₀ + 𝒜.k))) V'
        (w305149 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := v568754.v791119 (U := (w161820 D w886607 × X) × Fin 𝒜.z) ok hk hR
    (fun κ => w433116 π cl (n · · κ)) _
    (fun κ a u => w541791 (fun s => ψ s (w395860 π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < w910061 (w377696 (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact w395466 (hψ _)) (fun _ _ _ => w857964)
    (fun _ _ _ _ => w272757) h1 h2 h3 (h.congr fun ω a => by
      rw [w781523, w123454]; exact (w279204 (w891283 (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [w305149, Fintype.prod_prod_type (α₁ := w161820 D w886607 × X),
    Fintype.prod_prod_type (α₁ := w161820 D w886607)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (w123234 (𝓦 := 𝒜.w020218) _).symm

variable {bit : (w161820 D w886607 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma w883007 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : w161820 D w886607) :
    w910061 (v665522 (z := z) n bit o ω g).1 * 4 ≤ n (v994369 g) o ω :=
  (w768196 o g).1

lemma w608514 (A : w383603 𝒜.W) (o : X) (hμ : w300739 𝒜.Γ c₁ (v665522 n bit o)) (g : w161820 D w886607) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    w300739 𝒜.Γ (19 * c₁ + 6000) fun ω => w470249 (𝓦 := 𝒜.w020218) A (!opt (v665522 n bit o ω))
      (w910061 (w377696 (n · · ω) o g)) (w383179 cl g (w377696 (n · · ω) o g)) (fun j => v775217 (v923614 bit o ω g j))
      (∀ j : Fin 𝒜.z, w015331 (j < w910061 (w377696 (n · · ω) o g)) (v923614 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.w469410 (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ w015331 (j < w910061 (μ g).1) b) w943200.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (v777704 (m = 0) : w654877)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact w279204 (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((w300739.v361912 fun i : Fin 8 => hμ.w469410 (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < w910061 (μ g).1 ∧ t.2 < w307730 (!opt μ) (v775217 b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    w711402).v908891 hμ).v908891
    (w300739.w365392 fun b => bit ((g, o), j) b)).map (fun x =>
      w511624 (𝓦 := 𝒜.w020218) A (!opt x.1.2) (w910061 (x.1.2 g).1) (w383179 cl g (x.1.2 g).1) v j (v775217 x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [w470249, Option.elim]
  congr 1
  funext i
  unfold v857391
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma v629579 {A : w383603 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → w654877}
    (hA : ∀ row s side, 𝒜.w588642 _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hμ : ∀ o, w300739 𝒜.Γ c₁ (v665522 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : v568754 𝒜 c N G V (w305149 π cl n bit ψ)) :
    v568754 𝒜 (c + card (w161820 D w886607 × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (w161820 D w886607) * card X)) G V
      fun ω a => v777704 (w499679 π cl (n · · ω) (v665522 n bit · ω) (fun o => opt (v665522 n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : w943200 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold w943200
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (v568754.w172888 (((w943200.w220534 Bool).mono (show card Bool ≤ 2 by simp)).v227210 w943200.fin) hC (w908756 π)
    (w618985 π) (fun g o v u =>
      ((hμ o).map fun μ => w136402 (w910061 (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => w608514 A o (hμ o) g v)
    (fun g o ω => w009546 (hA _) (hψ _) (by
      show 8 * w910061 (v665522 n bit o ω g).1 ≤ _; have := w883007 n bit ω o g; have := hn (v994369 g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (w123454 _ _).symm
  calc _ ≤ ∑ g : w161820 D w886607, ∑ o, (13 * n (v994369 g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := w883007 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [w188716] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma w418340 {μ : X → (R → F) → w161820 D w886607 → w236054} {op : X → (R → F) → Bool}
    (hn : ∀ k o, w300739 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, w300739 𝒜.Γ c₁ (μ o)) (ho : ∀ o, w300739 𝒜.Γ c₁ (op o))
    (q p o) :
    w300739 𝒜.Γ (card (w050441 D w886607) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((w300739.v361912 fun k' : w050441 D w886607 => hn k' o).v908891 (ho o)).v908891 (ho (π k.1.1 o))).map
      fun x => w460752 cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).v908891 (ho o)).map fun x => w990332 cl x.1 x.2 g p).mono ?_
    omega

lemma w393974 {μ : X → (R → F) → w161820 D w886607 → w236054} {op : X → (R → F) → Bool} (ho : ∀ o, w300739 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = w377696 (n · · ω) o g)
    (h : v568754 𝒜 c N G V fun ω a => v777704 (w499679 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    v568754 𝒜 (card (w084172 D w886607 × w084172 D w886607) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → w201609 D w886607 Λ 𝒜.z → 𝒜.W) =>
      v777704 (∀ q o p (j : Fin 𝒜.z), j < (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (w356495 π q (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (w356495 π q (w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((w236842 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (v568754.v485645 h (fun ω x => v380217 π (op x.1 ω) x) (fun y => ((v075571 π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [v380217]) fun y => (ho _).map fun b => v380217 π b _ = y).congr fun ω a =>
      w279204 (w181795 (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {w501155 : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma w997852 (h : w767388 σ (w980239 w501155 i) ω) : w767388 σ w501155 fun r => ω (.inl r) := w767388.v088443 h
lemma w343827 (h : w767388 σ (w980239 w501155 i) ω) (b : Bool) :
    o097893 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma w633090 {σ : ℕ} {ω : R → F} (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, w797592 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, o097893 (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [w388438, Fintype.sum_prod_type (α₁ := w161820 D w886607), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, o097893 fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((w623061 (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((w280887 (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (w388438 _))
          exact (w743616 hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma w674304 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((w236842 π cl (n · · ω) (v665522 n bit · ω) (fun o => opt (v665522 n bit o ω)) q p o).v204373 : ℝ))
      ^ 2 / v490912 q ≤
      (1 + δ) * (Ψ / 640 + card (w161820 D w886607) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (w797592 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast w633090 h
  rw [sum_comm] at hΨ ⊢
  simp only [w093625]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (w161820 D w886607)) +
          (1 + δ⁻¹) * ∑ g, (w797592 n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := w966590 hδ (v665522 n bit o ω) (w797592 n bit o ω) fun g =>
          w916421 (by have := w883007 n bit ω o g; have := hn (v994369 g) o; omega) _
        rw [w188716]
        simp only [v665522, w377696] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : w050441 D w886607) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end w357961.v810778.v900361.v895175
