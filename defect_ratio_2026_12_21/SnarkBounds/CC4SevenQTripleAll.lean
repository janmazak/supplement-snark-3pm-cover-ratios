module

public import SnarkBounds.CC4SevenQTripleRows00
public import SnarkBounds.CC4SevenQTripleRows01
public import SnarkBounds.CC4SevenQTripleRows02
public import SnarkBounds.CC4SevenQTripleRows03
public import SnarkBounds.CC4SevenQTripleRows04
public import SnarkBounds.CC4SevenQTripleRows05
public import SnarkBounds.CC4SevenQTripleRows06
public import SnarkBounds.CC4SevenQTripleRows07
public import SnarkBounds.CC4SevenQTripleRows08
public import SnarkBounds.CC4SevenQTripleRows09
public import SnarkBounds.CC4SevenQTripleRows10
public import SnarkBounds.CC4SevenQTripleRows11
public import SnarkBounds.CC4SevenQTripleRows12
public import SnarkBounds.CC4SevenQTripleRows13
public import SnarkBounds.CC4SevenQTripleRows14
public import SnarkBounds.CC4SevenQTripleRows15
public import SnarkBounds.CC4SevenQTripleRows16
public import SnarkBounds.CC4SevenQTripleRows17
public import SnarkBounds.CC4SevenQTripleRows18
public import SnarkBounds.CC4SevenQTripleRows19
public import SnarkBounds.CC4SevenQTripleRows20
public import SnarkBounds.CC4SevenQTripleRows21
public import SnarkBounds.CC4SevenQTripleRows22
public import SnarkBounds.CC4SevenQTripleRows23
public import SnarkBounds.CC4SevenQTripleRows24
public import SnarkBounds.CC4SevenQTripleRows25
public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# All row checks of the local triple potential for `Q`

`rowOK_all` collects the 208 row checks of `CC4SevenQTripleRows00 ... Rows25` (each row is
one kernel check), and `qTriple_bound` is the local potential inequality for every triple
of local matchings of `Q`.
-/

namespace SnarkBounds.CC4SevenQTriple

theorem rowOK_all : ∀ i, i < 208 → rowOK i = true
  | 0, _ => qRow000
  | 1, _ => qRow001
  | 2, _ => qRow002
  | 3, _ => qRow003
  | 4, _ => qRow004
  | 5, _ => qRow005
  | 6, _ => qRow006
  | 7, _ => qRow007
  | 8, _ => qRow008
  | 9, _ => qRow009
  | 10, _ => qRow010
  | 11, _ => qRow011
  | 12, _ => qRow012
  | 13, _ => qRow013
  | 14, _ => qRow014
  | 15, _ => qRow015
  | 16, _ => qRow016
  | 17, _ => qRow017
  | 18, _ => qRow018
  | 19, _ => qRow019
  | 20, _ => qRow020
  | 21, _ => qRow021
  | 22, _ => qRow022
  | 23, _ => qRow023
  | 24, _ => qRow024
  | 25, _ => qRow025
  | 26, _ => qRow026
  | 27, _ => qRow027
  | 28, _ => qRow028
  | 29, _ => qRow029
  | 30, _ => qRow030
  | 31, _ => qRow031
  | 32, _ => qRow032
  | 33, _ => qRow033
  | 34, _ => qRow034
  | 35, _ => qRow035
  | 36, _ => qRow036
  | 37, _ => qRow037
  | 38, _ => qRow038
  | 39, _ => qRow039
  | 40, _ => qRow040
  | 41, _ => qRow041
  | 42, _ => qRow042
  | 43, _ => qRow043
  | 44, _ => qRow044
  | 45, _ => qRow045
  | 46, _ => qRow046
  | 47, _ => qRow047
  | 48, _ => qRow048
  | 49, _ => qRow049
  | 50, _ => qRow050
  | 51, _ => qRow051
  | 52, _ => qRow052
  | 53, _ => qRow053
  | 54, _ => qRow054
  | 55, _ => qRow055
  | 56, _ => qRow056
  | 57, _ => qRow057
  | 58, _ => qRow058
  | 59, _ => qRow059
  | 60, _ => qRow060
  | 61, _ => qRow061
  | 62, _ => qRow062
  | 63, _ => qRow063
  | 64, _ => qRow064
  | 65, _ => qRow065
  | 66, _ => qRow066
  | 67, _ => qRow067
  | 68, _ => qRow068
  | 69, _ => qRow069
  | 70, _ => qRow070
  | 71, _ => qRow071
  | 72, _ => qRow072
  | 73, _ => qRow073
  | 74, _ => qRow074
  | 75, _ => qRow075
  | 76, _ => qRow076
  | 77, _ => qRow077
  | 78, _ => qRow078
  | 79, _ => qRow079
  | 80, _ => qRow080
  | 81, _ => qRow081
  | 82, _ => qRow082
  | 83, _ => qRow083
  | 84, _ => qRow084
  | 85, _ => qRow085
  | 86, _ => qRow086
  | 87, _ => qRow087
  | 88, _ => qRow088
  | 89, _ => qRow089
  | 90, _ => qRow090
  | 91, _ => qRow091
  | 92, _ => qRow092
  | 93, _ => qRow093
  | 94, _ => qRow094
  | 95, _ => qRow095
  | 96, _ => qRow096
  | 97, _ => qRow097
  | 98, _ => qRow098
  | 99, _ => qRow099
  | 100, _ => qRow100
  | 101, _ => qRow101
  | 102, _ => qRow102
  | 103, _ => qRow103
  | 104, _ => qRow104
  | 105, _ => qRow105
  | 106, _ => qRow106
  | 107, _ => qRow107
  | 108, _ => qRow108
  | 109, _ => qRow109
  | 110, _ => qRow110
  | 111, _ => qRow111
  | 112, _ => qRow112
  | 113, _ => qRow113
  | 114, _ => qRow114
  | 115, _ => qRow115
  | 116, _ => qRow116
  | 117, _ => qRow117
  | 118, _ => qRow118
  | 119, _ => qRow119
  | 120, _ => qRow120
  | 121, _ => qRow121
  | 122, _ => qRow122
  | 123, _ => qRow123
  | 124, _ => qRow124
  | 125, _ => qRow125
  | 126, _ => qRow126
  | 127, _ => qRow127
  | 128, _ => qRow128
  | 129, _ => qRow129
  | 130, _ => qRow130
  | 131, _ => qRow131
  | 132, _ => qRow132
  | 133, _ => qRow133
  | 134, _ => qRow134
  | 135, _ => qRow135
  | 136, _ => qRow136
  | 137, _ => qRow137
  | 138, _ => qRow138
  | 139, _ => qRow139
  | 140, _ => qRow140
  | 141, _ => qRow141
  | 142, _ => qRow142
  | 143, _ => qRow143
  | 144, _ => qRow144
  | 145, _ => qRow145
  | 146, _ => qRow146
  | 147, _ => qRow147
  | 148, _ => qRow148
  | 149, _ => qRow149
  | 150, _ => qRow150
  | 151, _ => qRow151
  | 152, _ => qRow152
  | 153, _ => qRow153
  | 154, _ => qRow154
  | 155, _ => qRow155
  | 156, _ => qRow156
  | 157, _ => qRow157
  | 158, _ => qRow158
  | 159, _ => qRow159
  | 160, _ => qRow160
  | 161, _ => qRow161
  | 162, _ => qRow162
  | 163, _ => qRow163
  | 164, _ => qRow164
  | 165, _ => qRow165
  | 166, _ => qRow166
  | 167, _ => qRow167
  | 168, _ => qRow168
  | 169, _ => qRow169
  | 170, _ => qRow170
  | 171, _ => qRow171
  | 172, _ => qRow172
  | 173, _ => qRow173
  | 174, _ => qRow174
  | 175, _ => qRow175
  | 176, _ => qRow176
  | 177, _ => qRow177
  | 178, _ => qRow178
  | 179, _ => qRow179
  | 180, _ => qRow180
  | 181, _ => qRow181
  | 182, _ => qRow182
  | 183, _ => qRow183
  | 184, _ => qRow184
  | 185, _ => qRow185
  | 186, _ => qRow186
  | 187, _ => qRow187
  | 188, _ => qRow188
  | 189, _ => qRow189
  | 190, _ => qRow190
  | 191, _ => qRow191
  | 192, _ => qRow192
  | 193, _ => qRow193
  | 194, _ => qRow194
  | 195, _ => qRow195
  | 196, _ => qRow196
  | 197, _ => qRow197
  | 198, _ => qRow198
  | 199, _ => qRow199
  | 200, _ => qRow200
  | 201, _ => qRow201
  | 202, _ => qRow202
  | 203, _ => qRow203
  | 204, _ => qRow204
  | 205, _ => qRow205
  | 206, _ => qRow206
  | 207, _ => qRow207
  | n + 208, h => absurd h (by omega)

/-- The local potential inequality of `Q` for every triple of local matchings. -/
theorem qTriple_bound (x y z : Nat) (hx : x ∈ SnarkBounds.CC4SevenQLocal.qLocal)
    (hy : y ∈ SnarkBounds.CC4SevenQLocal.qLocal) (hz : z ∈ SnarkBounds.CC4SevenQLocal.qLocal) :
    pc48 (x ||| y ||| z) + (if qMu x y z 20 = 0 then 0 else 1) + (if qMu x y z 30 = 0 then 0 else 1)
        + hList.getD (8 * qMu x y z 2 + qMu x y z 9) 0 ≤
      42 + hList.getD (8 * qMu x y z 20 + qMu x y z 30) 0 :=
  qTriple_potential_list rowOK_all x y z hx hy hz

end SnarkBounds.CC4SevenQTriple
