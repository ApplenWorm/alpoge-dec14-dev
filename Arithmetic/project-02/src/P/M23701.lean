import P.M83051
import P.M89367
import P.M89875
import P.M78290
import P.M29164
import P.M03830

namespace w439130.w902588

open scoped Classical





open w048781.w848361 w048781.w499902 w048781.w350957
  w048781.w148233 w048781.w314455

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F)

private theorem w975346 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, w075335 φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [w075335 φ hz, show l - j + n - n = l - j by ring] at this

private theorem w241945 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (w484762 : z ∈ P.R) (π : F →ₗ[k] F) (w960712 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((v139867 φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      v139867 φ z n ∘ₗ LinearMap.mulLeft k g - v139867 φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      v139867 φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := v139867 φ z n
  have w815141 : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem w484762 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => w045606 P φ hz hR n fun i hi =>
      w975346 P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (w960712 _) (hB h hh j)
  have w076856 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, w480530 P φ z hR n hx, sub_self]
  have w238992 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, w076856 h hh _ (mul_mem (w815141 n) hr),
      map_zero, HahnSeries.coeff_zero]
  have w347809 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, w480530 P φ z hR n (mul_mem (w815141 n) hy), w075335 φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := w331002 P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (w076856 g hg) (w347809 f hf)
  have h2 := w331002 P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (w076856 f hf) (w347809 g hg)
  have h3 := w331002 P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (w076856 g hg) (w238992 f hf)
  have w167635 : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => w167635 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem w132002 : w371850 := by
  intro hT hH hO hU hD w313416 hM hA hC w126389 hV hP k F _ _ _ _ Φ P f g π w960712 hπ
  have w922698 : P.v121985 P.v901826 = 1 := P.w768506 hP
  obtain ⟨φ, hφ, w836293⟩ := hH k F P P.v901826 w922698
  have hR := v674953 P hO w126389 w922698 φ hφ
  obtain ⟨δ, w035517, w899938, hδ⟩ := w635454 P hD w922698 φ hφ Φ
  have w484762 : P.v901826 ∈ P.R := (w126389 k F P _).2 (Or.inr (by rw [w922698]; norm_num))
  have w462571 : ∀ (x : F) (m : ℕ), (-(P.v121985 x)).toNat ≤ m → P.v901826 ^ m * x ∈ P.R := by
    intro x m hm
    rw [w126389 k F P]
    have h1 : P.v494659 (m : ℤ) (P.v901826 ^ m) :=
      Or.inr (by rw [P.v182947 hM (P.w211839 hP), w922698]; simp)
    exact P.w826404 (by omega) (P.w058150 hM h1 (Or.inr le_rfl : P.v494659 (P.v121985 x) x))
  set n := (-(P.v121985 f)).toNat ⊔ (-(P.v121985 g)).toNat
  have hf : P.v901826 ^ n * f ∈ P.R := w462571 f n le_sup_left
  have hg : P.v901826 ^ n * g ∈ P.R := w462571 g n le_sup_right
  have w441061 : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.v901826 ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.v901826 ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.v901826 ^ (2 * n) * r) = (P.v901826 ^ n * g) * (P.v901826 ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem w484762 n) hr)
    have hfr : f * (P.v901826 ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.v901826 ^ (2 * n) * r) = (P.v901826 ^ n * f) * (P.v901826 ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem w484762 n) hr)
    have w625402 : f * (g * (P.v901826 ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.v901826 ^ (2 * n) * r)) =
        (P.v901826 ^ n * f) * (P.v901826 ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have w076394 : g * (f * (P.v901826 ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.v901826 ^ (2 * n) * r)) = f * (g * (P.v901826 ^ (2 * n) * r)) by ring]
      exact w625402
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ w625402, hπ _ hfr, hπ _ w076394, mul_left_comm, sub_self]
  obtain ⟨hfin, w592256⟩ := w266626 P hT φ w836293 hR _ (2 * n)
    (fun v => sub_mem (w960712 _) (w960712 _)) w441061
  refine ⟨hfin, ?_⟩
  have hres : Φ.v163401 P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.v163401
    rw [w211063 P φ hφ, mul_div_assoc, hδ]
  unfold w126199
  rw [w592256, hres, w326541 P φ w836293 hR δ w035517 w899938 n hf hg,
    ← w509301 P φ w836293 hR n hf hg]
  exact w241945 P φ w836293 hR w484762 π w960712 hπ n hf hg

end w439130.w902588
