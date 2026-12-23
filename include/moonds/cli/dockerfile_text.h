// Port of text_helpers.go
#pragma once
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
namespace moonds { namespace cli {
inline std::string CenterString(const std::string& s,std::size_t w){
  if(s.size()>=w)return s;
  std::size_t sw=w-s.size(),lw=sw/2,rw=sw-lw;
  return std::string(lw,' ')+s+std::string(rw,' ');
}
inline std::optional<std::string> ValidateDockerfileSafe(std::string_view s){
  for(std::size_t i=0;i<s.size();){
    uint8_t b=static_cast<uint8_t>(s[i]);
    if(b<0x20)return "dockerfile: control byte";
    if(b=='"'||b=='`'||b=='\\')return "dockerfile: char not allowed";
    if(b<0x80){++i;continue;}
    if((b&0xE0)==0xC0){if(i+1>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80)return "dockerfile: invalid UTF-8";i+=2;continue;}
    if((b&0xF0)==0xE0){if(i+2>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+2])&0xC0)!=0x80)return "dockerfile: invalid UTF-8";i+=3;continue;}
    if((b&0xF8)==0xF0){if(i+3>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+2])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+3])&0xC0)!=0x80)return "dockerfile: invalid UTF-8";i+=4;continue;}
    return "dockerfile: invalid UTF-8";
  }
  return std::nullopt;
}
inline std::optional<std::string> ValidateShellArgSafe(std::string_view s){
  for(std::size_t i=0;i<s.size();){
    uint8_t b=static_cast<uint8_t>(s[i]);
    if(b>=0x80){
      if((b&0xE0)==0xC0){if(i+1>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80)return "shell: invalid UTF-8";i+=2;continue;}
      if((b&0xF0)==0xE0){if(i+2>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+2])&0xC0)!=0x80)return "shell: invalid UTF-8";i+=3;continue;}
      if((b&0xF8)==0xF0){if(i+3>=s.size()||(static_cast<uint8_t>(s[i+1])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+2])&0xC0)!=0x80||(static_cast<uint8_t>(s[i+3])&0xC0)!=0x80)return "shell: invalid UTF-8";i+=4;continue;}
      return "shell: invalid UTF-8";
    }
    bool ok=(b>='A'&&b<='Z')||(b>='a'&&b<='z')||(b>='0'&&b<='9')||b=='_'||b=='.'||b=='/'||b=='-';
    if(!ok){return "shell: char not allowed";}
    ++i;
  }
  return std::nullopt;
}
}} // namespace moonds::cli
