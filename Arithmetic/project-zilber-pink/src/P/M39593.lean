module
public import P.M57387
public import P.M97714
public import P.M02932
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w871486 (P : Nat.Primes) (s : Finset (v921748 L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.v113605 = 𝔓)).card ≤ w008867 L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.v113605 = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨w472598, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ w472598
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (w637941 P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.v113605 = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [w966321 (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := w791498 (L := L) (P₀ : ℕ) ι₀
  have h3 : w008867 L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold w008867
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem w905478 (P : Nat.Primes) (p : v921748 L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.v113605 := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact w575112 ι

theorem w586363 (p : v921748 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (w008867 L p.1.P p.1.v113605 : ℝ≥0∞) * (h.w726129 p).v918804 t S =
      (h.A.pl p.1.P).T.rel (h.A.w199037 p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.w125661 p).u κ')
        (w796711 (h.A.pl p.1.P).T h.ω t (h.A.w199037 p.1.P (h.e κ S)) ⊓ (h.w125661 p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.v001542 p.1.P := h.w483140 p.1.P
  have hB := (h.A.w087250 p.1.P (h.e κ S)).1
  have hBs := h.w590016 p.1.P S
  have key : (h.w726129 p).v918804 t S = (h.w125661 p).w963359.T'.rel (h.w112163 p (h.w125661 p).w963359 (S.map (toF t)))
      ((h.w125661 p).w963359.iso κ' ((((h.w125661 p).w963359.iso κ).symm (h.w112163 p (h.w125661 p).w963359 S)).map t)) := rfl
  rw [key, ← (h.w125661 p).w963359.w549798, (h.w125661 p).w963359.w330436,
    h.w661759 p (h.w125661 p).w963359 (h.w125661 p).ε (h.w125661 p).hε (h.w125661 p).w316566 (h.w125661 p).hε0
      (h.w125661 p).hu (h.w125661 p).hu' (h.w125661 p).hcard,
    h.w661759 p (h.w125661 p).w963359 (h.w125661 p).ε (h.w125661 p).hε (h.w125661 p).w316566 (h.w125661 p).hε0
      (h.w125661 p).hu (h.w125661 p).hu' (h.w125661 p).hcard,
    w621820 _ _ hT (h.w125661 p).hε (h.w125661 p).hu (h.w125661 p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def w203708 (P : Nat.Primes) (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if w999793 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := w999793.1
    (h.w762389 hP 𝔓 w999793.2).ε
  else fun _ => 0

open Classical in
def w527223 (P : Nat.Primes) (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if w999793 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := w999793.1
    (h.w762389 hP 𝔓 w999793.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem w148970 (P : Nat.Primes) (hP : w767388 L P) (𝔓 : Ideal (𝓞 L))
    (w999793 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    w265047 P (h.w203708 P hP 𝔓) ∧ (∀ N : ℕ, h.w203708 P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.w203708 P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      w581611 (h.A.pl P).T h.ω (h.w203708 P hP 𝔓) (h.w527223 P hP 𝔓) := by
  haveI := w999793.1
  unfold w203708 w527223
  rw [dif_pos w999793, dif_pos w999793]
  exact ⟨(h.w762389 hP 𝔓 w999793.2).hε, (h.w762389 hP 𝔓 w999793.2).w316566, (h.w762389 hP 𝔓 w999793.2).hε0,
    (h.w762389 hP 𝔓 w999793.2).hu⟩

theorem w018827 (P : Nat.Primes) (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) (p : v921748 L) (hp : p.1.P = P)
    (hk : p.1.v113605 = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (w008867 L P 𝔓 : ℝ≥0∞) * (h.w726129 p).v918804 t S =
      (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
        (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.w586363 ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have w999793 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, w575112 ι⟩
  unfold w527223
  rw [dif_pos w999793]
  rfl

theorem w239058 (P : Nat.Primes) (s : Finset (v921748 L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.w726129 p).v918804 t S ≤ h.A.w546686 P (v675756 h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : w767388 L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.v001542 P := h.w483140 P
  have hB := (h.A.w087250 P (h.e κ S)).1
  have hBs := h.w590016 P S
  have hX := (h.A.w087250 P (h.e κ' (S.map (toF t)))).1
  have hXs := h.w590016 P (S.map (toF t))
  have hY : w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.w944867 _ _ hB.1
  have w502759 := w118337 t hBs
  have w373938 : w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (v747052.Sub.v146988 _ hB.2.1).trans (w242189 _)
  have key : h.A.w546686 P (v675756 h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.w199037 P (h.e κ' (S.map (toF t)))) (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S))) := by
    unfold v746865.w546686 w796711
    rw [h.w638201]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : v921748 L => p.1.v113605), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 w999793
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 w999793
    exact ⟨w277835 p, w905478 P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.w726129 p).v918804 t S
      = ∑ 𝔓 ∈ s.image (fun p : v921748 L => p.1.v113605), ∑ p ∈ s with p.1.v113605 = 𝔓, (h.w726129 p).v918804 t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : v921748 L => p.1.v113605)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : v921748 L => p.1.v113605),
          (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
            (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 w999793 => ?_
        haveI := (hs' 𝔓 w999793).1
        have w029106 : 0 < w008867 L P 𝔓 := (w452650 𝔓 (hs' 𝔓 w999793).2).1
        have hF : ∀ p ∈ s.filter (fun p : v921748 L => p.1.v113605 = 𝔓),
            (w008867 L P 𝔓 : ℝ≥0∞) * (h.w726129 p).v918804 t S =
              (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
                (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.w018827 P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := w871486 P s hs 𝔓
        have h0 : (w008867 L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast w029106.ne'
        have htop : (w008867 L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (w008867 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.v113605 = 𝔓, (h.w726129 p).v918804 t S ≤
            (w008867 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
              (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.v113605 = 𝔓, (h.w726129 p).v918804 t S
            = (w008867 L P 𝔓 : ℝ≥0∞)⁻¹ * ((w008867 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.v113605 = 𝔓, (h.w726129 p).v918804 t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (w008867 L P 𝔓 : ℝ≥0∞)⁻¹ * ((w008867 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
                (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.w199037 P (h.e κ' (S.map (toF t))) ⊓ h.w527223 P hP 𝔓 κ')
                (w796711 (h.A.pl P).T h.ω t (h.A.w199037 P (h.e κ S)) ⊓ h.w527223 P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        w046892 _ _ hT (fun N a ha => w289668 hP N a ha) _ hs' (h.w203708 P hP)
          (fun 𝔓 w999793 => (h.w148970 P hP 𝔓 (hs' 𝔓 w999793)).1)
          (fun 𝔓 w999793 => (h.w148970 P hP 𝔓 (hs' 𝔓 w999793)).2.1)
          (fun 𝔓 w999793 => (h.w148970 P hP 𝔓 (hs' 𝔓 w999793)).2.2.1) (h.w527223 P hP)
          (fun 𝔓 w999793 => (h.w148970 P hP 𝔓 (hs' 𝔓 w999793)).2.2.2) _ _ hX.1 hXs hX.2.1 hY w502759 w373938

end Ext

end w883580.Field

