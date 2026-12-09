/-
  Far221.CellCheck — kernel checks (by `decide +kernel`) that
  * every cut cell pair carries valid certificate data,
  * the per-pair coefficients assemble exactly to Q and C of the far-region certificate.
-/
import Far221.CellCoef

namespace L221

set_option maxRecDepth 100000

def allValid : Bool :=
  (List.range 3).all fun τ => (List.range 44).all fun c => (List.range 44).all fun d =>
    decide (cls τ c d ≠ 2) || validE τ c d (cutData τ c d)

theorem allValid_ok : allValid = true := by decide +kernel

theorem valid_of {τ c d : ℕ} (hτ : τ < 3) (hc : c < 44) (hd : d < 44) (h : cls τ c d = 2) :
    validE τ c d (cutData τ c d) = true := by
  have := allValid_ok
  simp only [allValid, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this τ hτ c hc d hd with h' | h'
  · exact absurd h h'
  · exact h'

theorem Csp_eq : Csp = Far221.Cc := by decide +kernel

def rowOK (k : ℕ) : Bool := (List.range 88).all fun l => decide (Qsp k l + Qsp l k = 2 * QmN k l)

theorem rowOK_0 : rowOK 0 = true := by decide +kernel
theorem rowOK_1 : rowOK 1 = true := by decide +kernel
theorem rowOK_2 : rowOK 2 = true := by decide +kernel
theorem rowOK_3 : rowOK 3 = true := by decide +kernel
theorem rowOK_4 : rowOK 4 = true := by decide +kernel
theorem rowOK_5 : rowOK 5 = true := by decide +kernel
theorem rowOK_6 : rowOK 6 = true := by decide +kernel
theorem rowOK_7 : rowOK 7 = true := by decide +kernel
theorem rowOK_8 : rowOK 8 = true := by decide +kernel
theorem rowOK_9 : rowOK 9 = true := by decide +kernel
theorem rowOK_10 : rowOK 10 = true := by decide +kernel
theorem rowOK_11 : rowOK 11 = true := by decide +kernel
theorem rowOK_12 : rowOK 12 = true := by decide +kernel
theorem rowOK_13 : rowOK 13 = true := by decide +kernel
theorem rowOK_14 : rowOK 14 = true := by decide +kernel
theorem rowOK_15 : rowOK 15 = true := by decide +kernel
theorem rowOK_16 : rowOK 16 = true := by decide +kernel
theorem rowOK_17 : rowOK 17 = true := by decide +kernel
theorem rowOK_18 : rowOK 18 = true := by decide +kernel
theorem rowOK_19 : rowOK 19 = true := by decide +kernel
theorem rowOK_20 : rowOK 20 = true := by decide +kernel
theorem rowOK_21 : rowOK 21 = true := by decide +kernel
theorem rowOK_22 : rowOK 22 = true := by decide +kernel
theorem rowOK_23 : rowOK 23 = true := by decide +kernel
theorem rowOK_24 : rowOK 24 = true := by decide +kernel
theorem rowOK_25 : rowOK 25 = true := by decide +kernel
theorem rowOK_26 : rowOK 26 = true := by decide +kernel
theorem rowOK_27 : rowOK 27 = true := by decide +kernel
theorem rowOK_28 : rowOK 28 = true := by decide +kernel
theorem rowOK_29 : rowOK 29 = true := by decide +kernel
theorem rowOK_30 : rowOK 30 = true := by decide +kernel
theorem rowOK_31 : rowOK 31 = true := by decide +kernel
theorem rowOK_32 : rowOK 32 = true := by decide +kernel
theorem rowOK_33 : rowOK 33 = true := by decide +kernel
theorem rowOK_34 : rowOK 34 = true := by decide +kernel
theorem rowOK_35 : rowOK 35 = true := by decide +kernel
theorem rowOK_36 : rowOK 36 = true := by decide +kernel
theorem rowOK_37 : rowOK 37 = true := by decide +kernel
theorem rowOK_38 : rowOK 38 = true := by decide +kernel
theorem rowOK_39 : rowOK 39 = true := by decide +kernel
theorem rowOK_40 : rowOK 40 = true := by decide +kernel
theorem rowOK_41 : rowOK 41 = true := by decide +kernel
theorem rowOK_42 : rowOK 42 = true := by decide +kernel
theorem rowOK_43 : rowOK 43 = true := by decide +kernel
theorem rowOK_44 : rowOK 44 = true := by decide +kernel
theorem rowOK_45 : rowOK 45 = true := by decide +kernel
theorem rowOK_46 : rowOK 46 = true := by decide +kernel
theorem rowOK_47 : rowOK 47 = true := by decide +kernel
theorem rowOK_48 : rowOK 48 = true := by decide +kernel
theorem rowOK_49 : rowOK 49 = true := by decide +kernel
theorem rowOK_50 : rowOK 50 = true := by decide +kernel
theorem rowOK_51 : rowOK 51 = true := by decide +kernel
theorem rowOK_52 : rowOK 52 = true := by decide +kernel
theorem rowOK_53 : rowOK 53 = true := by decide +kernel
theorem rowOK_54 : rowOK 54 = true := by decide +kernel
theorem rowOK_55 : rowOK 55 = true := by decide +kernel
theorem rowOK_56 : rowOK 56 = true := by decide +kernel
theorem rowOK_57 : rowOK 57 = true := by decide +kernel
theorem rowOK_58 : rowOK 58 = true := by decide +kernel
theorem rowOK_59 : rowOK 59 = true := by decide +kernel
theorem rowOK_60 : rowOK 60 = true := by decide +kernel
theorem rowOK_61 : rowOK 61 = true := by decide +kernel
theorem rowOK_62 : rowOK 62 = true := by decide +kernel
theorem rowOK_63 : rowOK 63 = true := by decide +kernel
theorem rowOK_64 : rowOK 64 = true := by decide +kernel
theorem rowOK_65 : rowOK 65 = true := by decide +kernel
theorem rowOK_66 : rowOK 66 = true := by decide +kernel
theorem rowOK_67 : rowOK 67 = true := by decide +kernel
theorem rowOK_68 : rowOK 68 = true := by decide +kernel
theorem rowOK_69 : rowOK 69 = true := by decide +kernel
theorem rowOK_70 : rowOK 70 = true := by decide +kernel
theorem rowOK_71 : rowOK 71 = true := by decide +kernel
theorem rowOK_72 : rowOK 72 = true := by decide +kernel
theorem rowOK_73 : rowOK 73 = true := by decide +kernel
theorem rowOK_74 : rowOK 74 = true := by decide +kernel
theorem rowOK_75 : rowOK 75 = true := by decide +kernel
theorem rowOK_76 : rowOK 76 = true := by decide +kernel
theorem rowOK_77 : rowOK 77 = true := by decide +kernel
theorem rowOK_78 : rowOK 78 = true := by decide +kernel
theorem rowOK_79 : rowOK 79 = true := by decide +kernel
theorem rowOK_80 : rowOK 80 = true := by decide +kernel
theorem rowOK_81 : rowOK 81 = true := by decide +kernel
theorem rowOK_82 : rowOK 82 = true := by decide +kernel
theorem rowOK_83 : rowOK 83 = true := by decide +kernel
theorem rowOK_84 : rowOK 84 = true := by decide +kernel
theorem rowOK_85 : rowOK 85 = true := by decide +kernel
theorem rowOK_86 : rowOK 86 = true := by decide +kernel
theorem rowOK_87 : rowOK 87 = true := by decide +kernel

theorem rowOK_all : ∀ k < 88, rowOK k = true := by
  intro k hk
  interval_cases k
  · exact rowOK_0
  · exact rowOK_1
  · exact rowOK_2
  · exact rowOK_3
  · exact rowOK_4
  · exact rowOK_5
  · exact rowOK_6
  · exact rowOK_7
  · exact rowOK_8
  · exact rowOK_9
  · exact rowOK_10
  · exact rowOK_11
  · exact rowOK_12
  · exact rowOK_13
  · exact rowOK_14
  · exact rowOK_15
  · exact rowOK_16
  · exact rowOK_17
  · exact rowOK_18
  · exact rowOK_19
  · exact rowOK_20
  · exact rowOK_21
  · exact rowOK_22
  · exact rowOK_23
  · exact rowOK_24
  · exact rowOK_25
  · exact rowOK_26
  · exact rowOK_27
  · exact rowOK_28
  · exact rowOK_29
  · exact rowOK_30
  · exact rowOK_31
  · exact rowOK_32
  · exact rowOK_33
  · exact rowOK_34
  · exact rowOK_35
  · exact rowOK_36
  · exact rowOK_37
  · exact rowOK_38
  · exact rowOK_39
  · exact rowOK_40
  · exact rowOK_41
  · exact rowOK_42
  · exact rowOK_43
  · exact rowOK_44
  · exact rowOK_45
  · exact rowOK_46
  · exact rowOK_47
  · exact rowOK_48
  · exact rowOK_49
  · exact rowOK_50
  · exact rowOK_51
  · exact rowOK_52
  · exact rowOK_53
  · exact rowOK_54
  · exact rowOK_55
  · exact rowOK_56
  · exact rowOK_57
  · exact rowOK_58
  · exact rowOK_59
  · exact rowOK_60
  · exact rowOK_61
  · exact rowOK_62
  · exact rowOK_63
  · exact rowOK_64
  · exact rowOK_65
  · exact rowOK_66
  · exact rowOK_67
  · exact rowOK_68
  · exact rowOK_69
  · exact rowOK_70
  · exact rowOK_71
  · exact rowOK_72
  · exact rowOK_73
  · exact rowOK_74
  · exact rowOK_75
  · exact rowOK_76
  · exact rowOK_77
  · exact rowOK_78
  · exact rowOK_79
  · exact rowOK_80
  · exact rowOK_81
  · exact rowOK_82
  · exact rowOK_83
  · exact rowOK_84
  · exact rowOK_85
  · exact rowOK_86
  · exact rowOK_87

theorem Qsp_sym {k l : ℕ} (hk : k < 88) (hl : l < 88) : Qsp k l + Qsp l k = 2 * QmN k l := by
  have := rowOK_all k hk
  simp only [rowOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this l hl

end L221
